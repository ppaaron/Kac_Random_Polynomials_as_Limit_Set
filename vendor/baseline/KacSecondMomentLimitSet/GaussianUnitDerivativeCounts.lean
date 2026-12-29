import KacSecondMomentLimitSet.JointUnitDerivativeTail
import KacSecondMomentLimitSet.CongruentCellCountTail

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

theorem gaussian_unit_derivative_count_tail {A D ζ Λ : ℝ} (hΛ : 0 < Λ)
    (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (N : ℕ) (a T : ℝ), 0 < a → 0 ≤ T → (N : ℝ) ≤ A * T →
      gaussianCoefficientMeasure.real {sample | ζ * T ≤
        (((univ : Finset (Fin N)).filter (fun i => sample ∈ gaussianUnitDerivativeBad (a + (i.val : ℝ)) M)).card : ℝ)} ≤
          128 * Real.exp (-(D * T)) := by
  obtain ⟨M, hM, hJoint⟩ := gaussian_joint_unit_derivative_bad_arbitrary_rate (by norm_num : (0 : ℝ) < 32) hΛ
  refine ⟨M, hM, ?_⟩
  intro N a T ha hT hN
  have hh := congruent_cell_bad_count_exponential_bound N
    (fun i => gaussianUnitDerivativeBad (a + (i.val : ℝ)) M)
    (by norm_num : (0 : ℝ) ≤ 2) hΛ.le hT hN hRate (by
      intro m v hv hMod
      have hvNat : StrictMono (fun i => (v i).val) := fun i j hij => hv hij
      have hWithin (i : Fin m) (_b : Fin 1) : a + ((v i).val : ℝ) ∈
          Icc (a + ((v i).val : ℝ)) (a + ((v i).val : ℝ) + 1) := ⟨le_rfl, by linarith⟩
      have hSep := congruent_unit_cells_separated (fun i => (v i).val) hvNat hMod a
        (fun i (_b : Fin 1) => a + ((v i).val : ℝ)) hWithin
      exact hJoint m (fun i => a + ((v i).val : ℝ)) (fun i => add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
        (fun i j => hSep i j 0 0))
  simpa only [show (64 : ℝ) * 2 = 128 by norm_num] using hh

end KacSecondMomentLimitSet
