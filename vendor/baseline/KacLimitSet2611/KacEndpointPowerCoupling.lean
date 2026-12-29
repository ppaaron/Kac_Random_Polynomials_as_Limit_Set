import KacLimitSet2611.KacEndpointVariableError
import KacLimitSet2611.KacCoupledEndpointCount

/-! Transfer the summable Gaussian endpoint tests under a polynomial
saving in all the finite prefix errors. -/
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

private theorem eventually_kacEndpointScale_lt_one :
    ∀ᶠ n : ℕ in atTop, finiteKacEndpointScale n (gaussianEndpointLastBox n)<1 := by
  filter_upwards [eventually_gaussianEndpointBlockSize_bounds (R := 1) (by omega)] with n h
  obtain ⟨hh,_,_,hsh,_,_⟩ := h
  let s := finiteKacEndpointScale n (gaussianEndpointLastBox n)
  let h := gaussianEndpointBlockSize 1 n
  change (h:ℝ)*s≤1/2 at hsh
  have h₁ : (1:ℝ)≤h := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hh)
  have hs : 0 ≤ s := (finiteKacEndpointScale_pos _ _).le
  have he := mul_le_mul_of_nonneg_right h₁ hs
  linarith only [hsh,he]

private theorem ae_kacPositiveEndpointRootCount_eventually_le_of_power_prefix
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ g : ℕ → Ω → ℕ → ℝ)
    (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    {C η : ℝ} (hη : 0<η)
    (herror : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ n+1,
      |kacSignedPrefixDifference (ξ n ω) (g n ω) 1 j| ≤ C*((n:ℝ)+1)^(1/2-η))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      (kacPositiveEndpointRootCount n (ξ n ω):ℝ) ≤ 2*ε*Real.log ((n:ℝ)+1) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R,hR⟩ := exists_nat_ge (6/(ε*Real.log 2))
  let r := R+1
  have hr : 0 < r := Nat.succ_pos _
  have hrad : 6 ≤ (r:ℝ)*ε*Real.log 2 := by
    rw [mul_assoc,←div_le_iff₀ (mul_pos hε hlog₂)]
    exact hR.trans (Nat.cast_le.mpr (Nat.le_succ R))
  have hpre₁ (n : ℕ) : μ.real (g n ⁻¹' gaussianFinitePrefixBad n) =
      gaussianCoefficientMeasure.real (gaussianFinitePrefixBad n) :=
    (hg n).measureReal_preimage (measurableSet_gaussianFinitePrefixBad n).nullMeasurableSet
  have hpre₂ (n : ℕ) : μ.real (g n ⁻¹' gaussianEndpointSamplesBad ε r n) =
      gaussianCoefficientMeasure.real (gaussianEndpointSamplesBad ε r n) :=
    (hg n).measureReal_preimage (measurableSet_gaussianEndpointSamplesBad ε r n).nullMeasurableSet
  have hs₁ : Summable (fun n => μ.real (g n ⁻¹' gaussianFinitePrefixBad n)) := by
    simp only [hpre₁]
    exact summable_gaussianFinitePrefixBad
  have hs₂ : Summable (fun n => μ.real (g n ⁻¹' gaussianEndpointSamplesBad ε r n)) := by
    simp only [hpre₂]
    exact summable_gaussianEndpointSamplesBad (ε := ε) (R := r) hr hrad
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs₁,
    ae_eventually_notMem_of_summable_measureReal hs₂,herror] with ω h₁ h₂ hω
  filter_upwards [h₁,h₂,hω,eventually_kacEndpointScale_lt_one,eventually_gaussianEndpoint_covers_core_gap,
    eventually_power_error_le_gaussianEndpointThreshold (C:=C) hη hε,
    eventually_gaussianEndpointBoxCount_le_mul_log hε,
    tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n h₁n h₂n hn hs hc hth hb hx
  exact kacPositiveEndpointRootCount_le_of_good_of_error hε.le hx hs hc h₂n h₁n hn hth hb

theorem ae_kacPositiveEndpointRootCount_div_log_tendsto_zero_of_power_prefix
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ g : ℕ → Ω → ℕ → ℝ)
    (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    {C η : ℝ} (hη : 0<η)
    (herror : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ n+1,
      |kacSignedPrefixDifference (ξ n ω) (g n ω) 1 j| ≤ C*((n:ℝ)+1)^(1/2-η)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (kacPositiveEndpointRootCount n (ξ n ω):ℝ)/Real.log (n:ℝ))
      atTop (𝓝 0) := by
  have h := ae_all_iff.mpr (fun j : ℕ =>
    ae_kacPositiveEndpointRootCount_eventually_le_of_power_prefix ξ g hg hη herror
      (show 0 < 1/(4*((j:ℝ)+1)) by positivity))
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j,eventually_ge_atTop (2:ℕ)] with n hn hn₂
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn₂
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hratio : Real.log ((n:ℝ)+1) ≤ 2*Real.log (n:ℝ) := by
    have hle : (n:ℝ)+1 ≤ (n:ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg (α := ℝ) n),hN]
    have hlog := Real.log_le_log (by positivity : 0<(n:ℝ)+1) hle
    simpa only [Real.log_pow,Nat.cast_ofNat] using hlog
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hln.le)]
  apply lt_of_le_of_lt _ hj
  apply (div_le_iff₀ hln).mpr
  calc
    _ ≤ (2*(1/(4*((j:ℝ)+1))))*Real.log ((n:ℝ)+1) := hn
    _ ≤ (2*(1/(4*((j:ℝ)+1))))*(2*Real.log (n:ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by field_simp; norm_num

theorem ae_kacEndpointRootCount_div_log_tendsto_zero_of_signed_power_prefix
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ g : ℕ → Ω → ℕ → ℝ)
    (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    {C η : ℝ} (hη : 0<η)
    (herror : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ n+1, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference (ξ n ω) (g n ω) σ j| ≤ C*((n:ℝ)+1)^(1/2-η)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (kacEndpointRootCount n (ξ n ω):ℝ)/Real.log (n:ℝ))
      atTop (𝓝 0) := by
  have h₁ := ae_kacPositiveEndpointRootCount_div_log_tendsto_zero_of_power_prefix ξ g hg hη
    (herror.mono (fun _ h => h.mono (fun _ hn j hj => hn j hj 1 abs_one)))
  have hsign (ξ g : ℕ → ℝ) (k : ℕ) :
      kacSignedPrefixDifference (alternatingKacCoefficients ξ) (alternatingKacCoefficients g) 1 k =
        kacSignedPrefixDifference ξ g (-1) k := by
    simp only [kacSignedPrefixDifference,one_pow,one_mul,alternatingKacCoefficients,mul_sub]
  have h₂ := ae_kacPositiveEndpointRootCount_div_log_tendsto_zero_of_power_prefix
    (fun n => alternatingKacCoefficients ∘ ξ n) (fun n => alternatingKacCoefficients ∘ g n)
    (fun n => alternatingKacCoefficients_preserving.comp (hg n)) hη (herror.mono (fun ω h =>
      h.mono (fun n hn j hj => by
        change |kacSignedPrefixDifference (alternatingKacCoefficients (ξ n ω))
          (alternatingKacCoefficients (g n ω)) 1 j|≤_
        rw [hsign]
        exact hn j hj (-1) (by norm_num))))
  filter_upwards [h₁,h₂] with ω h₁ω h₂ω
  simpa only [kacEndpointRootCount,Nat.cast_add,add_div,Function.comp_apply,add_zero] using h₁ω.add h₂ω


end KacLimitSet2611
