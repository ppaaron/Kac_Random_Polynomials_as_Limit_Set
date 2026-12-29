import KacSecondMomentLimitSet.FirstPrefixCrossing
import KacSecondMomentLimitSet.GaussianFiniteFormSubgaussian
import KacLimitSet2611.GaussianProductCoordinates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators NNReal

namespace KacSecondMomentLimitSet

theorem gaussian_prefix_eq_finite_form (m : ℕ) (g : ℕ → ℝ) :
    realPrefixSum gaussianCoefficient m g = gaussianFiniteForm (fun _ : Fin m => (1 : ℝ)) g := by
  simp only [realPrefixSum,gaussianFiniteForm,one_mul,gaussianCoefficient]
  exact (Fin.sum_univ_eq_sum_range (fun j => g j) m).symm

theorem gaussian_prefix_has_subgaussian_mgf (N m : ℕ) (hm : m ≤ N+1) :
    HasSubgaussianMGF (realPrefixSum gaussianCoefficient m) (⟨(N : ℝ)+1,by positivity⟩ : ℝ≥0) gaussianCoefficientMeasure := by
  have hEq : realPrefixSum gaussianCoefficient m = gaussianFiniteForm (fun _ : Fin m => (1 : ℝ)) :=
    funext (gaussian_prefix_eq_finite_form m)
  rw [hEq]
  apply gaussian_finite_form_has_subgaussian_mgf
  simp only [one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,NNReal.coe_mk]
  change (m : ℝ) ≤ (N : ℝ)+1
  exact_mod_cast hm

theorem gaussian_tail_path_preserving (j : ℕ) :
    MeasurePreserving (fun g : ℕ → ℝ => fun i => g (j+i)) gaussianCoefficientMeasure gaussianCoefficientMeasure := by
  exact ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _ (by intro i k h; omega)⟩

theorem gaussian_shifted_prefix_abs_tail (N j m : ℕ) (hm : m ≤ N+1) {t : ℝ} (ht : 0 ≤ t) :
    gaussianCoefficientMeasure.real {g | t ≤ |realPrefixSum (fun i g => g (j+i)) m g|} ≤
      2*Real.exp (-t^2/(2*((N : ℝ)+1))) := by
  have hPrefix := gaussian_prefix_has_subgaussian_mgf N m hm
  have hTail := gaussian_tail_path_preserving j
  have hMapped : HasSubgaussianMGF (realPrefixSum gaussianCoefficient m) (⟨(N : ℝ)+1,by positivity⟩ : ℝ≥0)
      (gaussianCoefficientMeasure.map (fun g : ℕ → ℝ => fun i => g (j+i))) := by rwa [hTail.map_eq]
  exact subgaussian_abs_tail (HasSubgaussianMGF.of_map hTail.measurable.aemeasurable hMapped) ht

end KacSecondMomentLimitSet
