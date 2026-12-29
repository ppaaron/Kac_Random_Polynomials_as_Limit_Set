import Mathlib

/-! Continuous first and second moments of actual real L2 random variables. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem l2_inner_eq_integral_mul (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫ = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  change (∫ ω, g ω * f ω ∂μ) = _
  congr 1
  ext ω
  exact mul_comm _ _

theorem l2_integral_eq_inner_one (f : Lp ℝ 2 μ) :
    (∫ ω, f ω ∂μ) = ⟪(memLp_const (1 : ℝ)).toLp (fun _ : Ω => (1 : ℝ)), f⟫ := by
  rw [l2_inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(memLp_const (1 : ℝ) (μ := μ) (p := 2)).coeFn_toLp] with ω hω
  simp only [hω, one_mul]

theorem continuous_l2_integral : Continuous (fun f : Lp ℝ 2 μ => ∫ ω, f ω ∂μ) := by
  simp_rw [l2_integral_eq_inner_one]
  exact continuous_const.inner continuous_id

omit [IsProbabilityMeasure μ] in
theorem continuous_l2_second_moment :
    Continuous (fun f : Lp ℝ 2 μ => ∫ ω, (f ω)^2 ∂μ) := by
  simp_rw [pow_two, ← l2_inner_eq_integral_mul]
  exact continuous_id.inner continuous_id

theorem l2_variance_eq (f : Lp ℝ 2 μ) :
    variance f μ = ⟪f,f⟫ - (∫ ω, f ω ∂μ)^2 := by
  rw [variance_eq_sub (Lp.memLp f), l2_inner_eq_integral_mul]
  simp only [pow_two, Pi.mul_apply]

theorem continuous_l2_variance : Continuous (fun f : Lp ℝ 2 μ => variance f μ) := by
  simp_rw [l2_variance_eq]
  exact (continuous_id.inner continuous_id).sub ((continuous_l2_integral (μ := μ)).pow 2)

theorem l2_covariance_eq (f g : Lp ℝ 2 μ) :
    covariance f g μ = ⟪f,g⟫ - (∫ ω, f ω ∂μ)*(∫ ω, g ω ∂μ) := by
  rw [covariance_eq_sub (Lp.memLp f) (Lp.memLp g), l2_inner_eq_integral_mul]
  rfl

omit [IsProbabilityMeasure μ] in
theorem l2_finset_sum_ae {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, f i : Lp ℝ 2 μ) =ᵐ[μ] fun ω => ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hsum
    simpa only [Finset.sum_insert ha, Pi.add_apply, hsum] using hadd

omit [IsProbabilityMeasure μ] in
theorem l2_weighted_finset_sum_ae {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, a i • f i : Lp ℝ 2 μ) =ᵐ[μ] fun ω => ∑ i ∈ s, a i * f i ω := by
  classical
  filter_upwards [l2_finset_sum_ae s (fun i => a i • f i),
    (Finset.eventually_all s).mpr (fun i _ => Lp.coeFn_smul (a i) (f i))] with ω hs ha
  rw [hs]
  exact Finset.sum_congr rfl (fun i hi => ha i hi)

end KacLimitSet2611
