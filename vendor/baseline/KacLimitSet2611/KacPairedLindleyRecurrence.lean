import KacLimitSet2611.ReflectedRadialRecurrence
import KacLimitSet2611.ReflectedPotentialDrift
import KacLimitSet2611.ResetRectangle

/-! Almost-sure Lindley recurrence for the actual paired coefficient sequence,
including the symmetric two-point coefficient law. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KacLimitSet2611

theorem integrable_abs_rpow_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {p q : ℝ} (hp : 0 < p) (h : p ≤ q) (hq : Integrable (fun ω => |X ω|^q) μ) :
    Integrable (fun ω => |X ω|^p) μ := by
  have hq0 := hp.trans_le h
  have hLp : MemLp X (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff hX.aestronglyMeasurable
      (by positivity) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hq
  have hm := hLp.mono_exponent (ENNReal.ofReal_le_ofReal h)
  have hi := hm.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using hi

private theorem iid_exists_pairedNoise_resetCones {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ μ)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hme : (∫ ω, ξ 0 ω ∂μ)=0) (hvar : (∫ ω, (ξ 0 ω)^2 ∂μ)=1) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ ∃ r > 0,
      (0 < μ {ω | pairedNoise σ (ξ 1 ω) (ξ 0 ω) ∈ horizontalResetCone r}) ∧
      (0 < μ {ω | pairedNoise σ (ξ 1 ω) (ξ 0 ω) ∈ verticalResetCone r}) := by
  by_cases hmag : ∃ b : ℝ, ∀ᵐ ω ∂μ, |ξ 0 ω| = b
  · obtain ⟨hH,_,hV,_⟩ := iid_constant_magnitude_four_axis_law hm hi hid hme hvar hmag 0
    have hpH : 0 < μ {ω | pairedIncrement (ξ 1 ω) (ξ 0 ω) = (2,0)} := by
      apply pos_of_ne_zero
      apply (measureReal_ne_zero_iff (measure_ne_top μ _)).mp
      change μ.real {ω | pairedIncrement (ξ (2*0+1) ω) (ξ (2*0) ω) = (2,0)} ≠ 0
      rw [hH]
      norm_num
    have hpV : 0 < μ {ω | pairedIncrement (ξ 1 ω) (ξ 0 ω) = (0,2)} := by
      apply pos_of_ne_zero
      apply (measureReal_ne_zero_iff (measure_ne_top μ _)).mp
      change μ.real {ω | pairedIncrement (ξ (2*0+1) ω) (ξ (2*0) ω) = (0,2)} ≠ 0
      rw [hV]
      norm_num
    have heq (x y : ℝ) : pairedNoise (-1) x y = pairedIncrement x y := by
      simp [pairedNoise,pairedIncrement,sub_eq_add_neg]
    refine ⟨-1,Or.inl rfl,2,by norm_num, ?_,?_⟩
    · apply hpH.trans_le (measure_mono _)
      intro ω hw
      change pairedNoise (-1) (ξ 1 ω) (ξ 0 ω) ∈ horizontalResetCone 2
      rw [heq,show pairedIncrement (ξ 1 ω) (ξ 0 ω)=(2,0) from hw]
      exact ⟨le_rfl,le_rfl⟩
    · apply hpV.trans_le (measure_mono _)
      intro ω hw
      change pairedNoise (-1) (ξ 1 ω) (ξ 0 ω) ∈ verticalResetCone 2
      rw [heq,show pairedIncrement (ξ 1 ω) (ξ 0 ω)=(0,2) from hw]
      exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨σ,hσ,hpos⟩ := iid_nonconstant_fixed_sign hm hi hid hvar hmag
    obtain ⟨r,hr,hpr⟩ := exists_positive_reset_threshold
      (Z:=fun ω => pairedNoise σ (ξ 1 ω) (ξ 0 ω)) (hpos 0)
    refine ⟨σ,hσ,r,hr,?_,?_⟩
    · exact hpr.trans_le (measure_mono (fun _ h => ⟨h.1,hr.le.trans h.2⟩))
    · exact hpr.trans_le (measure_mono (fun _ h => ⟨hr.le.trans h.1,h.2⟩))

/-- The original coefficient walk is recurrent at zero with only a finite
\(2+\delta\) absolute moment. One deterministic choice of sign suffices. -/
theorem ae_pairedLindley_recurrent_of_finite_absolute_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ μ)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hme : (∫ ω, ξ 0 ω ∂μ)=0) (hvar : (∫ ω, (ξ 0 ω)^2 ∂μ)=1)
    {δ : ℝ} (hδ : 0 < δ) (hMoment : Integrable (fun ω => |ξ 0 ω|^(2+δ)) μ) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ ∀ᵐ ω ∂μ, ∃ᶠ m in atTop,
      pairedLindley (fun j => σ*ξ (2*j+1) ω) (fun j => σ*ξ (2*j) ω) (m+1) = (0,0) := by
  obtain ⟨σ,hσ,r,hr,hH,hV⟩ := iid_exists_pairedNoise_resetCones hm hi hid hme hvar
  let Z := fun n ω => pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω)
  have hmZ (n : ℕ) : Measurable (Z n) := (measurable_pairedNoise_map σ).comp
    (measurable_coefficientBlock hm n)
  have hiZ : iIndepFun Z μ := iIndepFun_pairedNoise hm hi σ
  have hidZ (n : ℕ) : IdentDistrib (Z n) (Z 0) μ μ := identDistrib_pairedNoise hi hid σ n 0
  have hmξ (n : ℕ) : (∫ ω, ξ n ω ∂μ)=0 := (hid n).integral_eq.trans hme
  have hsξ (n : ℕ) : (∫ ω, (ξ n ω)^2 ∂μ)=1 :=
    ((hid n).comp (show Measurable (fun x : ℝ => x^2) by fun_prop)).integral_eq.trans hvar
  have hZMom (n : ℕ) := pairedNoise_raw_moments (hm (2*n+1)) (hm (2*n))
    (hi.indepFun (by omega : 2*n+1 ≠ 2*n)) (hmξ _) (hmξ _) (hsξ _) (hsξ _) hσ
  have hZ2 (n : ℕ) : MemLp (Z n) 2 μ := (hZMom n).1
  let γ := min δ 1
  have hγ : 0 < γ := lt_min hδ (by norm_num)
  have hγ₁ : γ ≤ 1 := min_le_right _ _
  have hiMoment : Integrable (fun ω => |ξ 0 ω|^(2+γ)) μ :=
    integrable_abs_rpow_of_le (hm 0) (by positivity)
      (add_le_add_right (min_le_left δ 1) 2) hMoment
  have hiZMoment : Integrable (fun ω => (Real.sqrt (pairSqLength (Z 0 ω)))^(2+γ)) μ := by
    simpa only [norm_toLp_pair_eq_sqrt] using
      iid_pairedNoise_finite_moment hm hid (show 0 < 2+γ by positivity) hiMoment σ 0
  obtain ⟨_,hM1,hM2,hS1,hS2,hMix⟩ := hZMom 0
  obtain ⟨a,R,ha,hR,hDrift⟩ := exists_lindleyPotential_nonpos_drift (hZ2 0)
    (by norm_num : 0 < (2:ℝ)) hγ hγ₁ hM1 hM2 hS1 hS2 hMix hiZMoment
  have hDriftAll n w (hw : R < lindleyPotential a w) :
      (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z n ω)) ∂μ) ≤ lindleyPotential a w := by
    have hmap : Measurable (fun z => lindleyPotential a (reflectedNoiseStep w z)) :=
      (measurable_lindleyPotential _).comp
        (measurable_reflectedNoiseStep.comp (measurable_const.prodMk measurable_id))
    exact ((hidZ n).comp hmap).integral_eq.trans_le (hDrift w hw)
  have hrec := ae_reflectedWalk_recurrent_of_radial_drift hmZ hZ2 hiZ hidZ ha.le hR hr hH hV hDriftAll
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hrec] with ω hω
  have ht : ∃ᶠ m in atTop, reflectedWalk (fun j => Z j ω) (m+1) = (0,0) := by
    apply frequently_atTop.mpr
    intro M
    obtain ⟨n,hn,hnZ⟩ := frequently_atTop.mp hω (M+1)
    exact ⟨n-1,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]⟩
  exact ht.mono (fun m hm' => (reflectedWalk_pairedNoise (fun j => ξ j ω) σ (m+1)).symm.trans hm')

end KacLimitSet2611

