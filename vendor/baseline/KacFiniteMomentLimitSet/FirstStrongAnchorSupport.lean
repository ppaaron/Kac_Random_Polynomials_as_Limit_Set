import KacFiniteMomentLimitSet.MaskedSmallSupport
import KacFiniteMomentLimitSet.CompactFilteredAnchor
import KacLimitSet2611.KacCompactRootSupport

set_option autoImplicit false

open Finset Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem first_small_nonzero_of_preanchor_mass
    (ξ : ℕ → ℝ) {n a k : ℕ} {b : ℝ} (ha : a ≤ n + 1)
    (hSmall : ∀ i < a, |ξ i| < b) (hk : k ≤ (kacActiveIndices a ξ).card) :
    ξ ∈ kacFirstSmallNonzeroEvent (n + 1) k b := by
  classical
  have hSub : kacActiveIndices a ξ ⊆ kacActiveIndices (n + 1) ξ := by
    intro i hi
    have h := mem_kacActiveIndices.mp hi
    exact mem_kacActiveIndices.mpr ⟨h.1.trans_le ha, h.2⟩
  refine ⟨hk.trans (Finset.card_le_card hSub), ?_⟩
  intro j hj
  have hLow := card_kacActiveIndices_lt_of_mem_first hj
  have hJa : j < a := by
    by_contra h
    have hAJ : a ≤ j := by omega
    have hSub' : kacActiveIndices a ξ ⊆ kacActiveIndices j ξ := by
      intro i hi
      have h := mem_kacActiveIndices.mp hi
      exact mem_kacActiveIndices.mpr ⟨h.1.trans_le hAJ, h.2⟩
    have hCard := Finset.card_le_card hSub'
    omega
  exact hSmall j hJa

theorem eulerEliminate_nonzero_iff (E : Finset ℕ) (ξ : ℕ → ℝ) (i : ℕ) :
    kacEulerEliminate E ξ i ≠ 0 ↔ i ∉ E ∧ ξ i ≠ 0 := by
  classical
  constructor
  · intro h
    have hFactors := mul_ne_zero_iff.mp h
    refine ⟨?_, hFactors.2⟩
    intro hi
    exact hFactors.1 (Finset.prod_eq_zero hi (sub_self _))
  · rintro ⟨hi, hξ⟩
    apply mul_ne_zero _ hξ
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro h
    have he : i = j := Nat.cast_injective h
    exact hi (he ▸ hj)

noncomputable def zeroMaskedSequence (E : Finset ℕ) (ξ : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i ∈ E then 0 else ξ i

theorem eulerEliminate_active_indices (E : Finset ℕ) (ξ : ℕ → ℝ) (n : ℕ) :
    kacActiveIndices n (kacEulerEliminate E ξ) = kacActiveIndices n (zeroMaskedSequence E ξ) := by
  classical
  ext i
  simp only [mem_kacActiveIndices, eulerEliminate_nonzero_iff, zeroMaskedSequence]
  by_cases hi : i ∈ E <;> simp only [hi, if_true, if_false, not_true_eq_false, false_and, ne_eq,
    not_false_eq_true, true_and, and_false]

theorem exists_first_strong_unmasked_anchor
    (E : Finset ℕ) (ξ : ℕ → ℝ) {V : ℕ} {b : ℝ} (hb : 0 < b)
    (hExists : ∃ a ≤ V, a ∉ E ∧ b ≤ |ξ a|) :
    ∃ a ≤ V, a ∉ E ∧ b ≤ |ξ a| ∧ ∀ i < a, |zeroMaskedSequence E ξ i| < b := by
  classical
  let A := fun a => a ≤ V ∧ a ∉ E ∧ b ≤ |ξ a|
  have hA : ∃ a, A a := hExists
  refine ⟨Nat.find hA, (Nat.find_spec hA).1, (Nat.find_spec hA).2.1, (Nat.find_spec hA).2.2, ?_⟩
  intro i hi
  by_cases hE : i ∈ E
  · simpa only [zeroMaskedSequence, if_pos hE, abs_zero] using hb
  · simp only [zeroMaskedSequence, if_neg hE]
    by_contra h
    have hStrong : b ≤ |ξ i| := le_of_not_gt h
    exact Nat.find_min hA hi ⟨hi.le.trans (Nat.find_spec hA).1, hE, hStrong⟩

theorem filtered_preanchor_mass_lt_of_small_support_avoidance
    (E : Finset ℕ) (ξ : ℕ → ℝ) {n a k : ℕ} {b : ℝ} (ha : a ≤ n + 1)
    (hSmall : ∀ i < a, |zeroMaskedSequence E ξ i| < b)
    (hAvoid : zeroMaskedSequence E ξ ∉ kacFirstSmallNonzeroEvent (n + 1) k b) :
    (kacActiveIndices a (kacEulerEliminate E ξ)).card < k := by
  rw [eulerEliminate_active_indices]
  by_contra h
  exact hAvoid (first_small_nonzero_of_preanchor_mass (zeroMaskedSequence E ξ) ha hSmall (by omega))

end KacFiniteMomentLimitSet
