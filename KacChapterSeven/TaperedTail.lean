import KacChapterSeven.Taper

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def taperBad (ε : ℝ) (k n : ℕ) := {x : Path | x ∈ safeBefore k n ∧
  (1/(2*π) + ε) * Real.log n <
    (realRootCount (kacPolynomial (tapered n x) n) (Icc 0 1):ℝ)}

def TaperedEstimate : Prop := ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ k in atTop,
  ∀ n : ℕ, height k ≤ n → outP.real (taperBad ε k n) ≤ δ

theorem taperBad_meas (ε : ℝ) (k n : ℕ) : MeasurableSet (taperBad ε k n) := by
  unfold taperBad
  rw [setOf_and]
  refine (safe_meas _ _).inter (measurableSet_lt measurable_const ?_)
  exact (Measurable.of_discrete (f := fun k : ℕ => (k:ℝ))).comp
    ((measurable_realRootCount_kacPolynomial_of_isCompact _ isCompact_Icc).comp
      (measurable_tapered n))

theorem taperBad_before (ε : ℝ) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    DependsBefore n (taperBad ε k n) := by
  intro x y he
  have hp := tapered_prefix hn he
  exact and_congr (safe_local _ _ x y he) (by rw [hp])

theorem spike_bound : ∀ᶠ k in atTop,
    (trials k : ℝ) * outwardLaw.real {x | height k/4 < x} ≤ 1 := by
  letI := outward_heavy.1
  filter_upwards [trials_bounds,scale_tendsto.eventually (eventually_ge_atTop 16000),
    scale_tendsto.eventually (eventually_ge_atTop (-shift)),
    scale_tendsto.eventually ((Real.tendsto_exp_div_pow_atTop 1).eventually
      (eventually_ge_atTop 8))] with k ht hk hs hh
  have ha : 0 < scale k := by linarith
  have hc := errorConstant_pos
  have hb := height_pos k
  have hq : 8*scale k ≤ height k := (le_div_iff₀ ha).mp (by simpa [height] using hh)
  have he : {x : ℝ | height k/4 < x} ⊆ beyond k := by
    intro x hx
    change height k/4 < x at hx
    exact lt_of_lt_of_le (by linarith only [hx,hq,hs] : scale k < x+shift) (le_abs_self _)
  apply le_trans (mul_le_mul ht.2.1 ((measureReal_mono he).trans (beyond_prob hk))
    measureReal_nonneg (by positivity))
  field_simp
  norm_num

theorem negative_of_tapered (h : TaperedEstimate) : NegativeHalfEstimate := by
  letI := outP_probability
  letI := outward_heavy.1
  intro ε hε δ hδ
  filter_upwards [h _ (half_pos hε) _ hδ,spike_bound,scale_tendsto.eventually
    (eventually_ge_atTop (4/ε))] with k hk hs hlarge
  intro n hn _
  have hl : 2 ≤ ε/2 * Real.log n := by
    have h₁ := (div_le_iff₀ hε).mp hlarge
    have h₂ : scale k ≤ Real.log n :=
      (Real.le_log_iff_exp_le ((height_pos _).trans_le hn)).mpr hn
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hε.le]
  have hpos : 0 < Real.log n := by by_contra! hh; nlinarith
  have hn' : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp ((height_pos _).trans_le hn)
  let A := taperBad (ε/2) k n
  let B := {x : Path | height k/4 < x 0}
  have hb : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hzero : ∀ᵐ x ∂outP, x 0 ≠ 0 :=
    (out_eval 0).quasiMeasurePreserving.ae (show ∀ᵐ x ∂outwardLaw, x ≠ 0 by
      rw [ae_iff]; simpa using outward_heavy.2.1 (measure_singleton (0:ℝ)))
  have hsub : negativeFailure ε k n ≤ᵐ[outP] ((A ∩ suffix n ⁻¹' B) : Set Path) := by
    filter_upwards [hzero] with x hx
    rintro ⟨ha,hb',hc⟩
    rw [normalizedRootCount,lt_div_iff₀ hpos] at hc
    have hu := Nat.cast_le (α:=ℝ) |>.mpr (negative_euler hn' hx)
    push_cast at hu
    exact ⟨⟨ha,by linarith only [hu,hc,hl]⟩,by simpa [B,suffix] using hb'⟩
  have hm : outP.real (negativeFailure ε k n) ≤ outP.real (A ∩ suffix n ⁻¹' B) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have heq : outP.real B = outwardLaw.real {x | height k/4 < x} :=
    (out_eval 0).measureReal_preimage (show MeasurableSet {x : ℝ | height k/4 < x} from
      measurableSet_lt measurable_const measurable_id).nullMeasurableSet
  rw [prefix_suffix_probability (taperBad_meas _ _ _) (taperBad_before _ _ hn') hb,heq] at hm
  apply le_trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
  rw [mul_left_comm]
  exact (mul_le_of_le_one_right measureReal_nonneg hs).trans (hk n hn)

end KacChapterSeven
