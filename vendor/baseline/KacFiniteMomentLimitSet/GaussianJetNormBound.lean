import KacFiniteMomentLimitSet.GaussianSechHigherJets
import KacFiniteMomentLimitSet.FilteredDerivativeFilter

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 Finset
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem gaussianSechHigherJetL2_norm_sq_stationary (q : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ‖gaussianSechHigherJetL2 q u‖ ^ 2 = ‖gaussianSechHigherJetL2 q v‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  simp_rw [← real_inner_self_eq_norm_sq,
    gaussianSechHigherJetL2_inner_spectral q q hu hu,
    gaussianSechHigherJetL2_inner_spectral q q hv hv, sub_self]

theorem norm_finset_sum_smul_sq_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (a : ι → ℝ) (v : ι → E) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have hNorm := norm_sum_le s (fun i => a i • v i)
  simp only [norm_smul, Real.norm_eq_abs] at hNorm
  have hSq : ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ (∑ i ∈ s, |a i| * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hCS := sum_mul_sq_le_sq_mul_sq s (fun i => |a i|) (fun i => ‖v i‖)
  simpa only [sq_abs] using hSq.trans hCS

noncomputable def gaussianJetNormBudget (k : ℕ) : ℝ :=
  1 + ∑ q : Fin (k + 1), ‖gaussianSechHigherJetL2 q.val 2‖ ^ 2

theorem gaussianJetNormBudget_positive (k : ℕ) : 0 < gaussianJetNormBudget k := by
  unfold gaussianJetNormBudget
  positivity

theorem gaussianSechHigherJets_norm_sum_bound (k : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ q : Fin (k + 1), ‖gaussianSechHigherJetL2 q.val u‖ ^ 2) ≤ gaussianJetNormBudget k := by
  simp_rw [gaussianSechHigherJetL2_norm_sq_stationary _ hu (by norm_num : (0 : ℝ) < 2)]
  unfold gaussianJetNormBudget
  linarith

theorem gaussianSech_unit_jet_coefficient_lower (k : ℕ) {u : ℝ} (hu : 0 < u)
    (a : Fin (k + 1) → ℝ)
    (hUnit : ‖∑ q : Fin (k + 1), a q • gaussianSechHigherJetL2 q.val u‖ ^ 2 = 1) :
    (gaussianJetNormBudget k)⁻¹ ≤ ∑ q : Fin (k + 1), a q ^ 2 := by
  have hCS := norm_finset_sum_smul_sq_le univ a (fun q : Fin (k + 1) => gaussianSechHigherJetL2 q.val u)
  rw [hUnit] at hCS
  have hCoeff : 0 ≤ ∑ q : Fin (k + 1), a q ^ 2 := sum_nonneg (fun q _ => sq_nonneg (a q))
  have hBudget := mul_le_mul_of_nonneg_left (gaussianSechHigherJets_norm_sum_bound k hu) hCoeff
  have hOne := hCS.trans hBudget
  rw [inv_eq_one_div, div_le_iff₀ (gaussianJetNormBudget_positive k)]
  exact hOne

end KacFiniteMomentLimitSet
