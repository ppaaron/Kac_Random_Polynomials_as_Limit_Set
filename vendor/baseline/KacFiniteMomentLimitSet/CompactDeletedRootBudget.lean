import KacFiniteMomentLimitSet.FirstStrongAnchorSupport

set_option autoImplicit false

open Finset Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def compactDeletedRootBudget (B b c r : ℝ) (k V ℓ : ℕ) : ℝ :=
  (k : ℝ) + (ℓ : ℝ) +
    (Real.log ((B / b) * ((k : ℝ) + (V : ℝ) + 1)) +
      ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) + ((k : ℝ) + 1) * |Real.log c| + c +
      ((ℓ : ℝ) + 1) * (-Real.log (1 - Real.exp (-c)))) / (-Real.log (r / Real.exp (-2 * c)))

set_option maxHeartbeats 2200000 in
theorem compact_deleted_root_budget_of_anchor
    (E : Finset ℕ) (ξ : ℕ → ℝ) {n a k V ℓ : ℕ} {B b c r : ℝ}
    (hE : E.card ≤ k) (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hrR : r < Real.exp (-2 * c))
    (ha : a ≤ n) (haV : a ≤ k + V) (haE : a ∉ E) (hAnchor : b ≤ |ξ a|)
    (hMass : (kacActiveIndices a (kacEulerEliminate E ξ)).card ≤ ℓ)
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * Real.sqrt ((i : ℝ) + 1)) :
    (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ compactDeletedRootBudget B b c r k V ℓ := by
  classical
  let l := (kacActiveIndices a (kacEulerEliminate E ξ)).card
  let j := E.card + 1
  have hBound := compact_root_bound_after_outlier_deletion E ξ hB hb ha haE hAnchor hc hr hrR hCoeff
  change (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ (E.card : ℝ) + (l : ℝ) +
    (Real.log ((B / b) * ((a : ℝ) + 1)) + Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log c + c +
      ((l : ℝ) + 1) * (-Real.log (1 - Real.exp (-c)))) / (-Real.log (r / Real.exp (-2 * c))) at hBound
  have hD : 0 < -Real.log (r / Real.exp (-2 * c)) := neg_pos.mpr
    (Real.log_neg (div_pos hr (Real.exp_pos _)) ((div_lt_one (Real.exp_pos _)).mpr hrR))
  have hGap : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hLogGap : 0 ≤ -Real.log (1 - Real.exp (-c)) := neg_nonneg.mpr
    (Real.log_nonpos hGap.le (by linarith only [Real.exp_pos (-c)]))
  have hJ : (j : ℝ) ≤ (k : ℝ) + 1 := by dsimp only [j]; exact_mod_cast Nat.add_le_add_right hE 1
  have hL : (l : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hMass
  have hEreal : (E.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hE
  have hAreal : (a : ℝ) ≤ (k : ℝ) + (V : ℝ) := by exact_mod_cast haV
  have hLogC : Real.log ((B / b) * ((a : ℝ) + 1)) ≤
      Real.log ((B / b) * ((k : ℝ) + (V : ℝ) + 1)) := by
    apply Real.log_le_log (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith only [hAreal]) (by positivity)
  have hLogJ : Real.log ((j : ℝ) + 1) ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith only [hJ])
  have hFac : Real.log (j.factorial : ℝ) ≤ ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) :=
    (log_factorial_le_entropy j).trans (mul_le_mul hJ hLogJ
      (Real.log_nonneg (by have h := Nat.cast_nonneg (α := ℝ) j; linarith only [h])) (by positivity))
  have hNeg : -(j : ℝ) * Real.log c ≤ ((k : ℝ) + 1) * |Real.log c| := by
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log c)) (Nat.cast_nonneg (α := ℝ) j)
    have h₂ := mul_le_mul_of_nonneg_right hJ (abs_nonneg (Real.log c))
    nlinarith only [h₁, h₂]
  have hLterm := mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ (ℓ : ℝ) + 1 by linarith only [hL]) hLogGap
  have hNumerator : Real.log ((B / b) * ((a : ℝ) + 1)) + Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log c + c +
      ((l : ℝ) + 1) * (-Real.log (1 - Real.exp (-c))) ≤
      Real.log ((B / b) * ((k : ℝ) + (V : ℝ) + 1)) +
        ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) + ((k : ℝ) + 1) * |Real.log c| + c +
        ((ℓ : ℝ) + 1) * (-Real.log (1 - Real.exp (-c))) := by
    linarith only [hLogC, hFac, hNeg, hLterm]
  have hRatio := div_le_div_of_nonneg_right hNumerator hD.le
  dsimp only [compactDeletedRootBudget]
  linarith only [hBound, hRatio, hEreal, hL]

theorem compact_deleted_root_budget_of_early_anchor
    (E : Finset ℕ) (ξ : ℕ → ℝ) {n k V ℓ : ℕ} {B b c r : ℝ}
    (hE : E.card ≤ k) (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hrR : r < Real.exp (-2 * c)) (hn : k + V ≤ n)
    (hExists : ∃ a < k + V, a ∉ E ∧ b ≤ |ξ a|)
    (hAvoid : zeroMaskedSequence E ξ ∉ kacFirstSmallNonzeroEvent (n + 1) ℓ b)
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * Real.sqrt ((i : ℝ) + 1)) :
    (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ compactDeletedRootBudget B b c r k V ℓ := by
  have hSome : ∃ a ≤ k + V, a ∉ E ∧ b ≤ |ξ a| := by
    obtain ⟨a, ha, hA⟩ := hExists
    exact ⟨a, ha.le, hA⟩
  obtain ⟨a, haV, haE, hAnchor, hSmall⟩ := exists_first_strong_unmasked_anchor E ξ hb hSome
  have ha : a ≤ n := haV.trans hn
  have hMass := filtered_preanchor_mass_lt_of_small_support_avoidance E ξ (ha.trans (Nat.le_succ _)) hSmall hAvoid
  exact compact_deleted_root_budget_of_anchor E ξ hE hB hb hc hr hrR ha haV haE hAnchor hMass.le hCoeff

end KacFiniteMomentLimitSet
