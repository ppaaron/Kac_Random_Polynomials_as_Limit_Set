import KacFiniteMomentLimitSet.SparseCoreLeftLimit
import KacFiniteMomentLimitSet.SlowNatGrowth

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem exists_transfer_window_scales :
    ∃ q : ℝ → ℕ, Monotone q ∧ (∀ T, 1 ≤ q T) ∧ Tendsto q atTop atTop ∧
      (∀ᶠ T : ℝ in atTop, (q T : ℝ) ≤ T ^ (1 / 16 : ℝ)) ∧
      (∀ᶠ T : ℝ in atTop,
        2 ≤ sparseCoreLeft T (q T : ℝ) ∧
        sparseCoreLeft T (q T : ℝ) ≤ sparseCoreRight T ∧
        sparseCoreRight T - sparseCoreLeft T (q T : ℝ) ≤ T) ∧
      Tendsto (fun T : ℝ => sparseCoreLeft T (q T : ℝ) / T) atTop (𝓝 0) ∧
      (∀ᶠ T : ℝ in atTop, (q T : ℝ) ≤ Real.sqrt T) := by
  obtain ⟨q, hMono, hOne, hTop, hEvent⟩ := exists_slow_nat_growth (fun (_ : ℕ) (_ : ℝ) => True)
    (fun _ => Filter.Eventually.of_forall (fun _ => trivial)) (by norm_num : (0 : ℝ) < 1 / 16)
  have hSmall : ∀ᶠ T : ℝ in atTop, (q T : ℝ) ≤ T ^ (1 / 16 : ℝ) := hEvent.mono (fun _ h => h.1)
  refine ⟨q, hMono, hOne, hTop, hSmall, ?_, sparseCoreLeft_div_tendsto_zero q hOne hTop, ?_⟩
  · filter_upwards [hSmall, hTop.eventually (eventually_ge_atTop (4 : ℕ)),
      eventually_sparse_core_window_geometry (by norm_num : (0 : ℝ) < 7 / 8)] with T hSmall hFour hGeom
    have hFourReal : (4 : ℝ) ≤ (q T : ℝ) := by exact_mod_cast hFour
    exact hGeom (q T : ℝ) hFourReal (by simpa only [show (1 - (7 / 8 : ℝ)) / 2 = 1 / 16 by norm_num] using hSmall)
  · filter_upwards [hSmall, eventually_ge_atTop (1 : ℝ)] with T hSmall hT
    rw [Real.sqrt_eq_rpow]
    exact hSmall.trans (Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2))

end KacFiniteMomentLimitSet
