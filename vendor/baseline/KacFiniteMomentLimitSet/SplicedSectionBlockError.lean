import KacFiniteMomentLimitSet.PrefixRestorationBound
import KacFiniteMomentLimitSet.DiagonalAnalyticRepresentation
import KacFiniteMomentLimitSet.SparseCoreWindow

set_option autoImplicit false

open Filter Finset Set KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_two_small_exponential_errors {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, 2 * Real.exp (-2 * T ^ κ) ≤ Real.exp (-T ^ κ) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hκ)).eventually
    (eventually_ge_atTop (2 : ℝ))] with T hT
  calc
    _ ≤ Real.exp (T ^ κ) * Real.exp (-2 * T ^ κ) := mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 1800000 in
theorem spliced_selected_block_section_error
    (X Y : ℕ → ℝ) (g : ℤ → ℝ) {b n : ℕ} {q p κ : ℝ}
    (hb : 1 ≤ b) (hn : n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b))
    (hNo : ¬(retainedSupport (sparseBlockScale (dyadicLogScale b) q) p n X).Nonempty)
    (hAgree : ∀ i ∈ Finset.Ico (2 ^ (b - 1)) (2 * 2 ^ b), Y i = X i)
    (hX : ∀ i < 2 * 2 ^ b, |X i| ≤ Real.exp (2 * dyadicLogScale b))
    (hY : ∀ i < 2 * 2 ^ b, |Y i| ≤ Real.exp (2 * dyadicLogScale b))
    (hRep : ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ,
      z.re ∈ Icc (Real.log (sparseBlockScale (dyadicLogScale b) q : ℝ) / 2)
        (gaussianCoreRight (dyadicLogScale b)) → |z.im| ≤ 1 / 4 →
      ‖smallReversedComplexSection X (sparseBlockScale (dyadicLogScale b) q) p n σ z -
        complexGaussianDegreeRaw n g σ z‖ ≤ Real.exp (-2 * dyadicLogScale b ^ κ))
    (hRestore : 16 * Real.exp (3 * dyadicLogScale b - (dyadicLogScale b) ^ 2 / 8) ≤
      Real.exp (-2 * dyadicLogScale b ^ κ))
    (hTwo : 2 * Real.exp (-2 * dyadicLogScale b ^ κ) ≤ Real.exp (-dyadicLogScale b ^ κ)) :
    ∀ σ : ℝ, |σ| = 1 → ∀ z ∈ closedRealTube (sparseCoreLeft (dyadicLogScale b) q)
      (sparseCoreRight (dyadicLogScale b)) (1 / 16),
      ‖fullReversedComplexSection Y n σ z - complexGaussianDegreeRaw n g σ z‖ ≤
        Real.exp (-dyadicLogScale b ^ κ) := by
  intro σ hσ z hz
  let T := dyadicLogScale b
  let m := 2 ^ (b - 1)
  have hK : 2 * m = 2 ^ b := by
    dsimp only [m]
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hb]
  have hT : 0 < T := by
    dsimp only [T]
    rw [dyadicLogScale_eq]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by norm_num))
  have hExp : Real.exp T = ((2 ^ b : ℕ) : ℝ) := dyadicLogScale_exp b
  have hN : (n : ℝ) + 1 ≤ 4 * Real.exp T := by
    have hN' : n + 1 ≤ 2 * 2 ^ b := by have h := (Finset.mem_Ico.mp hn).2; omega
    have hN'' : ((n + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ b : ℕ) : ℝ) := Nat.cast_le.mpr hN'
    push_cast at hN''
    rw [hExp, Nat.cast_pow, Nat.cast_ofNat]
    have hPow : 0 ≤ (2 : ℝ) ^ b := by positivity
    nlinarith only [hN'', hPow]
  have hAgree' : ∀ i ≤ n, m ≤ i → Y i = X i := by
    intro i hi him
    exact hAgree i (Finset.mem_Ico.mpr ⟨him, hi.trans_lt (Finset.mem_Ico.mp hn).2⟩)
  have hRect : z.re ∈ Icc (Real.log (sparseBlockScale T q : ℝ) / 2) (gaussianCoreRight T) ∧ |z.im| ≤ 1 / 4 := by
    apply sparse_core_tube_in_rectangle (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) z
    obtain ⟨u, hu, hzu⟩ := hz
    exact ⟨u, ⟨hu.1, by linarith only [hu.2]⟩, hzu⟩
  have hx : 0 ≤ z.re := (div_nonneg (Real.log_natCast_nonneg _) (by norm_num)).trans hRect.1.1
  have hm : Real.exp T ≤ 2 * (m : ℝ) := by rw [hExp]; exact_mod_cast hK.symm.le
  have hnM : 2 * m ≤ n := hK ▸ (Finset.mem_Ico.mp hn).1
  have hRest := (prefix_restoration_complex_bound Y X hT hσ hnM hm hN hAgree'
    (fun i hi => hY i (hi.trans_lt (Finset.mem_Ico.mp hn).2))
    (fun i hi => hX i (hi.trans_lt (Finset.mem_Ico.mp hn).2)) hx hRect.2 hRect.1.2).trans hRestore
  have hOld : ‖fullReversedComplexSection X n σ z - complexGaussianDegreeRaw n g σ z‖ ≤ Real.exp (-2 * T ^ κ) := by
    rw [fullReversedComplexSection_eq_small_of_no_retained X (sparseBlockScale T q) p n hNo]
    exact hRep σ hσ z hRect.1 hRect.2
  calc
    _ = ‖(fullReversedComplexSection Y n σ z - fullReversedComplexSection X n σ z) +
        (fullReversedComplexSection X n σ z - complexGaussianDegreeRaw n g σ z)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ Real.exp (-2 * T ^ κ) + Real.exp (-2 * T ^ κ) := add_le_add hRest hOld
    _ = 2 * Real.exp (-2 * T ^ κ) := by ring
    _ ≤ _ := hTwo

end KacFiniteMomentLimitSet
