import KacFiniteMomentLimitSet.GrowingCutOutlierCount
import KacFiniteMomentLimitSet.InitialWindowScales

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem initial_window_outlier_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p L₀ A T : ℝ}
    (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hL₀ : 1 ≤ L₀) (hA : 0 ≤ A) (hT : 0 < T) (n : ℕ) :
    (iidCoefficientMeasure ν).real {ξ | (initialWindowOutlierCap A T : ℝ) ≤
      ((finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n ξ).card : ℝ)} ≤
      Real.exp (finiteOutlierMomentConstant ν p - (p / 2) * A * T) := by
  have hCut : 1 ≤ initialWindowCut L₀ T := hL₀.trans (initialWindowCut_lower (zero_le_one.trans hL₀) hT.le)
  have hTail := finite_outlier_count_logarithmic_chernoff hCut hp hM n (initialWindowOutlierCap A T : ℝ)
  have hRate := mul_le_mul_of_nonneg_left (initialWindowOutlierCap_log_cut_lower hL₀ hA hT)
    (show 0 ≤ p / 2 by linarith only [hp])
  exact hTail.trans (Real.exp_le_exp.mpr (by nlinarith only [hRate]))

theorem initial_window_reversed_outlier_union_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p L₀ A T : ℝ}
    (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hL₀ : 1 ≤ L₀) (hA : 0 ≤ A) (hT : 0 < T) (S : Finset ℕ) :
    (iidCoefficientMeasure ν).real {ξ | ∃ n ∈ S,
      initialWindowOutlierCap A T <
        (finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n (reverseCoefficientPrefix n ξ)).card} ≤
      (S.card : ℝ) * Real.exp (finiteOutlierMomentConstant ν p - (p / 2) * A * T) := by
  classical
  let E (n : S) : Set (ℕ → ℝ) := {ξ | initialWindowOutlierCap A T <
    (finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n.val (reverseCoefficientPrefix n.val ξ)).card}
  have hEq : {ξ | ∃ n ∈ S, initialWindowOutlierCap A T <
      (finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n (reverseCoefficientPrefix n ξ)).card} = ⋃ n : S, E n := by
    ext ξ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩, fun ⟨n, h⟩ => ⟨n, n.property, h⟩⟩
  have hEach (n : S) : (iidCoefficientMeasure ν).real (E n) ≤
      Real.exp (finiteOutlierMomentConstant ν p - (p / 2) * A * T) := by
    let B := {ξ : ℕ → ℝ | (initialWindowOutlierCap A T : ℝ) ≤
      ((finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n.val ξ).card : ℝ)}
    have hSub : E n ⊆ reverseCoefficientPrefix n.val ⁻¹' B := by
      intro ξ hξ
      change (initialWindowOutlierCap A T : ℝ) ≤
        ((finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n.val (reverseCoefficientPrefix n.val ξ)).card : ℝ)
      exact_mod_cast Nat.le_of_lt hξ
    exact (measureReal_mono hSub).trans ((measureReal_preimage_le_of_preserving
      (measurePreserving_reverseCoefficientPrefix ν n.val) B).trans
      (initial_window_outlier_count_tail hp hM hL₀ hA hT n.val))
  rw [hEq]
  exact (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum (fun n _ => hEach n)).trans_eq (by simp))

end KacFiniteMomentLimitSet
