import KacLimitSet2611.GaussianJointSignChange
import KacLimitSet2611.GaussianZeroIntervals

/-! Sign-product inclusion-exclusion for the actual simultaneous sign-change event. -/

open MeasureTheory Filter Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem measurable_real_sign : Measurable (Real.sign : ℝ → ℝ) := by
  unfold Real.sign
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

private theorem abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

theorem indicator_strictSignChange_eq_sign_product {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (if x*y < 0 then (1 : ℝ) else 0) = (1 - Real.sign x * Real.sign y) / 2 := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · norm_num [Real.sign_of_neg hx, Real.sign_of_neg hy, not_lt_of_ge (mul_pos_of_neg_of_neg hx hy).le]
  · norm_num [Real.sign_of_neg hx, Real.sign_of_pos hy, mul_neg_of_neg_of_pos hx hy]
  · norm_num [Real.sign_of_pos hx, Real.sign_of_neg hy, mul_neg_of_pos_of_neg hx hy]
  · norm_num [Real.sign_of_pos hx, Real.sign_of_pos hy, not_lt_of_ge (mul_pos hx hy).le]

theorem measurableSet_gaussianSimultaneousSignChange {ι : Type*} [Fintype ι] (u h : ι → ℝ) :
    MeasurableSet (gaussianSimultaneousSignChange u h) := by
  rw [gaussianSimultaneousSignChange, Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_lt
    ((measurable_gaussianRegularProcess (u i)).mul (measurable_gaussianRegularProcess (u i + h i)))
    measurable_const)

theorem gaussianSimultaneousSignChange_measure_eq_sign_product_expansion {ι : Type*} [Fintype ι]
    (u h : ι → ℝ) :
    gaussianCoefficientMeasure.real (gaussianSimultaneousSignChange u h) =
      (2 : ℝ)⁻¹ ^ Fintype.card ι *
        ∑ s ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ)^s.card *
          (∫ ω, ∏ i ∈ s, (Real.sign (gaussianRegularProcess (u i) ω) *
            Real.sign (gaussianRegularProcess (u i + h i) ω)) ∂gaussianCoefficientMeasure) := by
  classical
  let E := gaussianSimultaneousSignChange u h
  let P (i : ι) (ω : ℕ → ℝ) :=
    Real.sign (gaussianRegularProcess (u i) ω) * Real.sign (gaussianRegularProcess (u i + h i) ω)
  have hmP (i : ι) : Measurable (P i) :=
    (measurable_real_sign.comp (measurable_gaussianRegularProcess (u i))).mul
      (measurable_real_sign.comp (measurable_gaussianRegularProcess (u i + h i)))
  have hP (s : Finset ι) : Integrable (fun ω => ∏ i ∈ s, P i ω) gaussianCoefficientMeasure := by
    apply (integrable_const (1 : ℝ)).mono'
      (Finset.measurable_prod _ (fun i _ => hmP i)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro i _
    dsimp only [P]
    rw [abs_mul]
    exact mul_le_one₀ (abs_real_sign_le_one _) (abs_nonneg _) (abs_real_sign_le_one _)
  have hnonzero : ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ i : ι,
      gaussianRegularProcess (u i) ω ≠ 0 ∧ gaussianRegularProcess (u i + h i) ω ≠ 0 :=
    ae_all_iff.mpr (fun i => (gaussianRegularProcess_ne_zero_ae (u i)).and
      (gaussianRegularProcess_ne_zero_ae (u i + h i)))
  have hind (ω : ℕ → ℝ) : E.indicator (fun _ => (1 : ℝ)) ω =
      ∏ i, (if gaussianRegularProcess (u i) ω * gaussianRegularProcess (u i + h i) ω < 0
        then (1 : ℝ) else 0) := by
    by_cases hE : ω ∈ E
    · rw [indicator_of_mem hE]
      exact (Finset.prod_eq_one (fun i _ => if_pos (hE i))).symm
    · rw [indicator_of_notMem hE]
      obtain ⟨i, hi⟩ := not_forall.mp hE
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  have he : ∀ᵐ ω ∂gaussianCoefficientMeasure,
      E.indicator (fun _ => (1 : ℝ)) ω = (2 : ℝ)⁻¹ ^ Fintype.card ι *
        ∑ s ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ)^s.card * ∏ i ∈ s, P i ω := by
    filter_upwards [hnonzero] with ω hω
    rw [hind]
    have hs (i : ι) : (if gaussianRegularProcess (u i) ω *
        gaussianRegularProcess (u i + h i) ω < 0 then (1 : ℝ) else 0) = (1 - P i ω)/2 :=
      indicator_strictSignChange_eq_sign_product (hω i).1 (hω i).2
    simp_rw [hs, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [mul_comm]
    simp only [sub_eq_neg_add, Finset.prod_add, Finset.prod_neg, Finset.prod_const, one_pow, mul_one]
  calc
    _ = ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂gaussianCoefficientMeasure :=
      (integral_indicator_one (measurableSet_gaussianSimultaneousSignChange u h)).symm
    _ = _ := by
      rw [integral_congr_ae he, integral_const_mul,
        integral_finset_sum _ (fun s _ => (hP s).const_mul ((-1 : ℝ)^s.card))]
      simp only [integral_const_mul, P]

end KacLimitSet2611
