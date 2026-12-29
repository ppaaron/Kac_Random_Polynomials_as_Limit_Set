import KacLimitSet2611.GaussianJetLaw

/-! Integrability of arbitrary finite products of absolute Gaussian values. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace KacLimitSet2611

theorem gaussianRegularValues_hasGaussianLaw {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    HasGaussianLaw (fun ω i => gaussianRegularProcess (u i) ω) gaussianCoefficientMeasure :=
  gaussianJet_finiteJoint (fun i => Sum.inl (u i))

theorem integrable_gaussianRegularValues_abs_product {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Integrable (fun ω => ∏ i, |gaussianRegularProcess (u i) ω|) gaussianCoefficientMeasure := by
  let p : ℝ≥0∞ := ((Fintype.card ι + 1 : ℕ) : ℝ≥0∞)
  have hp : p ≠ ∞ := ENNReal.natCast_ne_top _
  have hp0 : p ≠ 0 := by positivity
  have h (i : ι) : MemLp (fun ω => |gaussianRegularProcess (u i) ω|) p gaussianCoefficientMeasure := by
    simpa only [Real.norm_eq_abs] using ((gaussianRegularValues_hasGaussianLaw u).eval i |>.memLp hp).norm
  have hprod := MemLp.prod' (s := (Finset.univ : Finset ι)) (p := fun _ => p) (fun i _ => h i)
  apply hprod.integrable
  apply ENNReal.one_le_inv.mpr
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ≥0∞) ≤ p := by
    change (Fintype.card ι : ℝ≥0∞) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ≥0∞)
    exact_mod_cast Nat.le_succ _
  calc
    _ ≤ p * p⁻¹ := by gcongr
    _ = 1 := ENNReal.mul_inv_cancel hp0 hp

noncomputable def gaussianValueAbsProductMoment {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  ∫ ω, ∏ i, |gaussianRegularProcess (u i) ω| ∂gaussianCoefficientMeasure

theorem gaussianValueAbsProductMoment_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    0 ≤ gaussianValueAbsProductMoment u :=
  integral_nonneg (fun _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))

theorem integral_gaussianRegularValues_scaled_abs_product {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (a : ι → ℝ) :
    (∫ ω, ∏ i, |a i * gaussianRegularProcess (u i) ω| ∂gaussianCoefficientMeasure) =
      (∏ i, |a i|) * gaussianValueAbsProductMoment u := by
  simp_rw [abs_mul, Finset.prod_mul_distrib, integral_const_mul, gaussianValueAbsProductMoment]

end KacLimitSet2611
