import KacFiniteMomentLimitSet.TransferWindowEdges

set_option autoImplicit false

open Filter Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_reference_window_edge_geometry (q : ℝ → ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      0 < kacMainWindowStart (15 / 16) n ∧
      kacMainWindowStart (15 / 16) n ≤ transferLeftEdge q (dyadicLogScale b) ∧
      sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ) ≤ transferLeftEdge q (dyadicLogScale b) ∧
      sparseCoreRight (dyadicLogScale b) ≤ gaussianFiniteCoreEndpoint n ∧
      gaussianFiniteCoreEndpoint n ≤ transferRightEdge (dyadicLogScale b) ∧
      sparseCoreRight (dyadicLogScale b) ≤ transferRightEdge (dyadicLogScale b) := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog2Six : Real.log 2 ≤ 6 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  filter_upwards [dyadicLogScale_tendsto.eventually (eventually_ge_atTop (max 2 (Real.log 2)))] with b hb
  intro n hn
  let T := dyadicLogScale b
  have hTwo : 2 ≤ T := (le_max_left _ _).trans hb
  have hTL2 : Real.log 2 ≤ T := (le_max_right _ _).trans hb
  have hTpos : 0 < T := by linarith only [hTwo]
  have hLogN := dyadicLogScale_degree_bounds hn
  have hLnPos : 0 < Real.log (n : ℝ) := hTpos.trans_le hLogN.1
  have hLnOne : 1 ≤ Real.log (n : ℝ) := by linarith only [hTwo, hLogN.1]
  have hLnLnLo : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hLnOne
  have hLnLnHi : Real.log (Real.log (n : ℝ)) ≤ Real.log T + Real.log 2 := by
    have hLnHi : Real.log (n : ℝ) ≤ 2 * T := by linarith only [hLogN.2, hTL2]
    have h := Real.log_le_log hLnPos hLnHi
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hTpos.ne'] at h
    linarith only [h]
  have hPowNonneg : 0 ≤ (T + Real.log 2) ^ (15 / 16 : ℝ) :=
    Real.rpow_nonneg (by linarith only [hTpos, hLog2]) _
  have hLeftNonneg := sparseCoreLeft_nonneg T (q T : ℝ)
  have hMainPos : 0 < kacMainWindowStart (15 / 16) n := Real.rpow_pos_of_pos hLnPos _
  refine ⟨hMainPos, ?_, ?_, ?_, ?_, ?_⟩
  · have hPow := Real.rpow_le_rpow hLnPos.le hLogN.2 (by norm_num : (0 : ℝ) ≤ 15 / 16)
    change (Real.log (n : ℝ)) ^ (15 / 16 : ℝ) ≤ _
    dsimp only [transferLeftEdge]
    linarith only [hPow, hLeftNonneg]
  · dsimp only [transferLeftEdge]
    linarith only [hPowNonneg]
  · dsimp only [sparseCoreRight, gaussianCoreRight, gaussianFiniteCoreEndpoint]
    linarith only [hLogN.1, hLnLnHi, hLog2Six]
  · dsimp only [gaussianFiniteCoreEndpoint, transferRightEdge]
    linarith only [hLogN.2, hLnLnLo]
  · dsimp only [sparseCoreRight, gaussianCoreRight, transferRightEdge]
    linarith only [Real.log_nonneg (show 1 ≤ T by linarith only [hTwo]), hLog2]

end KacFiniteMomentLimitSet
