import KacLimitSet2611.GaussianLinearWindowLaw
import KacLimitSet2611.KacFiniteExponentialMomentLimsup

/-! Section 5.1. Every fixed deterministic lacunary sequence has the
ordinary normalized real-root count, almost surely for that sequence. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

def IsKacLacunary (s : ℕ → ℕ) : Prop :=
  ∃ ρ : ℝ, 1<ρ ∧ 0<s 0 ∧ ∀ k, ρ*(s k:ℝ) ≤ (s (k+1):ℝ)

theorem IsKacLacunary.strictMono_and_log_lower {s : ℕ → ℕ} (h : IsKacLacunary s) :
    StrictMono s ∧ ∃ c>0, ∀ k : ℕ, c*(k:ℝ) ≤ Real.log (s k:ℝ) := by
  obtain ⟨ρ,hρ,h₀,hstep⟩ := h
  have hρ₀ : 0<ρ := zero_lt_one.trans hρ
  have hg (k : ℕ) : ρ^k≤(s k:ℝ) := by
    induction k with
    | zero => simpa only [pow_zero,Nat.cast_one] using
        (Nat.cast_le.mpr (show 1 ≤ s 0 from h₀) : ((1:ℕ):ℝ)≤_)
    | succ k ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hρ₀.le).trans (hstep k)
  have hpos (k : ℕ) : 0<(s k:ℝ) := (pow_pos hρ₀ _).trans_le (hg k)
  constructor
  · apply strictMono_nat_of_lt_succ
    intro k
    have hh : (s k:ℝ)<ρ*(s k:ℝ) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hρ (hpos k)
    exact_mod_cast hh.trans_le (hstep k)
  · refine ⟨Real.log ρ,Real.log_pos hρ,fun k => ?_⟩
    have hh := Real.log_le_log (pow_pos hρ₀ k) (hg k)
    rw [Real.log_pow,mul_comm] at hh
    exact hh

theorem iidKac_ae_total_tendsto_on_each_lacunary_subsequence
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1)
    (s : ℕ → ℕ) (hs : IsKacLacunary s) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ univ ∘ s) atTop (𝓝 (2/Real.pi)) := by
  obtain ⟨hsM,c,hc,hlog⟩ := hs.strictMono_and_log_lower
  have hsT := hsM.tendsto_atTop
  obtain ⟨μ,hμ,X,G,hX,hG,hI,hE,hO,hM⟩ :=
    exists_kac_exterior_window_coupling_of_exponential_moment hExp hmean hsq
  letI : IsProbabilityMeasure μ := hμ
  let a := kacMainWindowStart (15/16)
  let b := gaussianFiniteCoreEndpoint
  have hab : ∀ᶠ n in atTop, 0<a n ∧ a n<b n :=
    eventually_kacMainWindowStart_lt_coreEndpoint (by norm_num)
  have ha : Tendsto (fun n : ℕ => a n/Real.log n) atTop (𝓝 0) :=
    tendsto_kacMainWindowStart_div_log (by norm_num)
  have hb : Tendsto (fun n : ℕ => (2*b n)/Real.log n) atTop (𝓝 1) := by
    have ht := tendsto_gaussianFiniteCoreEndpoint_div_log.const_mul 2
    rw [show (2:ℝ)*(1/2)=1 by norm_num] at ht
    simpa only [mul_div_assoc] using ht
  have hGT := hG.quasiMeasurePreserving.ae
    (ae_gaussianDegree_exterior_div_log_tendsto_on_linear_log_subsequence s hsT
      (hab.mono (fun _ h => ⟨h.1.le,h.2⟩)) ha hb hc (Eventually.of_forall hlog))
  let E (ξ : ℕ → ℝ) := Tendsto (normalizedRootCount ξ univ ∘ s) atTop (𝓝 (2/Real.pi))
  have hMeas : MeasurableSet {ξ | E ξ} := measurableSet_tendsto_fun
    (f:=fun k ξ => normalizedRootCount ξ univ (s k))
    (fun k => measurable_normalizedRootCount_univ (s k))
    (g:=fun _ => 2/Real.pi) measurable_const
  have hA : ∀ᵐ ω ∂μ, E (X ω) := by
    filter_upwards [hI,hE,hO,hM,hGT] with ω hi he ho hm hg
    let F := normalizedRootCount (X ω) {x | 1 < |x|}
    let P (n : ℕ) := (kacReciprocalMainCount (X ω) n (a n) (b n):ℝ)/Real.log (n:ℝ)
    let W (n : ℕ) := (gaussianDegreeExteriorZeroCount n (a n) (b n) (G ω):ℝ)/Real.log (n:ℝ)
    have hd := tendsto_kacExterior_sub_main_of_origin_and_endpoints
      (hab.mono fun _ h => h.1) ho he
    change Tendsto (fun n => F n-P n) atTop (𝓝 0) at hd
    change Tendsto (fun n => P n-W n) atTop (𝓝 0) at hm
    have hW : Tendsto (W ∘ s) atTop (𝓝 (1/Real.pi)) := hg
    have ht := (hi.comp hsT).add (((hd.add hm).comp hsT).add hW)
    rw [zero_add,zero_add,show (1:ℝ)/Real.pi+1/Real.pi=2/Real.pi by ring] at ht
    apply ht.congr
    intro k
    simp only [Function.comp_apply]
    rw [normalizedRootCount_inner_add_exterior]
    change _+((F (s k)-P (s k))+(P (s k)-W (s k))+W (s k))=_+F (s k)
    ring
  have hh := (ae_map_iff hX.measurable.aemeasurable hMeas).mpr hA
  rwa [hX.map_eq] at hh

end KacLimitSet2611
