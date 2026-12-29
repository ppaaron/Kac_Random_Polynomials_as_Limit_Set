import KacFiniteMomentLimitSet.LocalRootThreshold
import KacFiniteMomentLimitSet.SmallJetCellBudget

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_bad_cell_root_budget {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop,
      1 + 128 * M * (localRootThreshold T : ℝ) * (smallJetCellThreshold η T : ℝ) ≤ ε * T := by
  let η : ℝ := ε / (1024 * M)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hGrowth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
    (eventually_ge_atTop (1024 * M / ε))
  refine ⟨η, hη, ?_⟩
  filter_upwards [hGrowth, eventually_ge_atTop (2 / ε), eventually_ge_atTop (1 : ℝ)]
    with T hGrowth hTε hT
  have hTPos : 0 < T := zero_lt_one.trans_le hT
  have hU : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hV : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hPower : T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T := by
    rw [← Real.rpow_add hTPos]
    norm_num
  have hSmall := Nat.ceil_lt_add_one (mul_nonneg hη.le hV)
  change (smallJetCellThreshold η T : ℝ) < η * T ^ (1 / 4 : ℝ) + 1 at hSmall
  have hProduct : (localRootThreshold T : ℝ) * (smallJetCellThreshold η T : ℝ) ≤
      2 * η * T + 2 * T ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ (2 * T ^ (3 / 4 : ℝ)) * (η * T ^ (1 / 4 : ℝ) + 1) :=
        mul_le_mul (localRootThreshold_bounds hT).2 hSmall.le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hU)
      _ = 2 * η * (T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) + 2 * T ^ (3 / 4 : ℝ) := by ring
      _ = _ := by rw [hPower]
  have hCoefficient : 256 * M * η = ε / 4 := by dsimp only [η]; field_simp; ring
  have hLeading : 128 * M * (2 * η * T) = (ε / 4) * T := by
    calc
      _ = (256 * M * η) * T := by ring
      _ = _ := by rw [hCoefficient]
  have hScale := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hGrowth) hU
  have hResidual : 256 * M * T ^ (3 / 4 : ℝ) ≤ (ε / 4) * T := by
    have he : (T ^ (1 / 4 : ℝ) * ε) * T ^ (3 / 4 : ℝ) = ε * T := by
      calc
        _ = ε * (T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [hPower]
    rw [he] at hScale
    nlinarith only [hScale]
  have hOne : 1 ≤ (ε / 2) * T := by
    have h := (div_le_iff₀ hε).mp hTε
    nlinarith only [h]
  have hBound := mul_le_mul_of_nonneg_left hProduct (by positivity : 0 ≤ 128 * M)
  rw [mul_add, hLeading] at hBound
  nlinarith only [hBound, hResidual, hOne]

end KacFiniteMomentLimitSet
