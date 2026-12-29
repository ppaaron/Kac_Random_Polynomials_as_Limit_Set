import KacFiniteMomentLimitSet.CompactDeletedRootBudget
import KacLimitSet2611.KacReversedSupportTail
import KacLimitSet2611.KacSymmetricRootCounts

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem realRootCount_Icc_zero_le_Ioc_add_one (P : Polynomial ℝ) (r : ℝ) :
    realRootCount P (Icc 0 r) ≤ realRootCount P (Ioc 0 r) + 1 := by
  have hSub : Icc (0 : ℝ) r ⊆ Ioc 0 r ∪ {0} := by
    intro x hx
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl ⟨by have hx0 := hx.1; rcases lt_or_eq_of_le hx0 with h' | h'; exact h'; exact (h h'.symm).elim, hx.2⟩
  exact (realRootCount_mono P hSub).trans ((realRootCount_union_le P _ _).trans
    (Nat.add_le_add_left (realRootCount_singleton_le_one P 0) _))

theorem zeroMaskedSequence_unit_phase_abs
    (E : Finset ℕ) (ξ α : ℕ → ℝ) (hα : ∀ i, |α i| = 1) (i : ℕ) :
    |zeroMaskedSequence E (fun j => α j * ξ j) i| = |zeroMaskedSequence E ξ i| := by
  classical
  by_cases hi : i ∈ E
  · simp only [zeroMaskedSequence, if_pos hi]
  · simp only [zeroMaskedSequence, if_neg hi, abs_mul, hα, one_mul]

theorem compact_deleted_unit_phase_root_budget
    (E : Finset ℕ) (ξ α : ℕ → ℝ) (hα : ∀ i, |α i| = 1)
    {n k V ℓ : ℕ} {B b c r : ℝ}
    (hE : E.card ≤ k) (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hrR : r < Real.exp (-2 * c)) (hn : k + V ≤ n)
    (hExists : ∃ a < k + V, a ∉ E ∧ b ≤ |ξ a|)
    (hAvoid : zeroMaskedSequence E ξ ∉ kacFirstSmallNonzeroEvent (n + 1) ℓ b)
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * Real.sqrt ((i : ℝ) + 1)) :
    (realRootCount (kacPolynomial (fun i => α i * ξ i) n) (Icc 0 r) : ℝ) ≤
      compactDeletedRootBudget B b c r k V ℓ + 1 := by
  have hExists' : ∃ a < k + V, a ∉ E ∧ b ≤ |α a * ξ a| := by
    obtain ⟨a, ha, hE, hA⟩ := hExists
    exact ⟨a, ha, hE, by simpa only [abs_mul, hα, one_mul] using hA⟩
  have hAvoid' : zeroMaskedSequence E (fun i => α i * ξ i) ∉ kacFirstSmallNonzeroEvent (n + 1) ℓ b := by
    intro h
    exact hAvoid ((kacFirstSmallNonzeroEvent_congr_abs
      (fun j _ => zeroMaskedSequence_unit_phase_abs E ξ α hα j)).mp h)
  have hBound := compact_deleted_root_budget_of_early_anchor E (fun i => α i * ξ i)
    hE hB hb hc hr hrR hn hExists' hAvoid'
    (fun i hi hE => by simpa only [abs_mul, hα, one_mul] using hCoeff i hi hE)
  have hCount := (Nat.cast_le (α := ℝ)).mpr (realRootCount_Icc_zero_le_Ioc_add_one
    (kacPolynomial (fun i => α i * ξ i) n) r)
  push_cast at hCount
  linarith only [hCount, hBound]

theorem compact_deleted_signed_root_budget
    (E : Finset ℕ) (ξ : ℕ → ℝ) (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {n k V ℓ : ℕ} {B b c r : ℝ}
    (hE : E.card ≤ k) (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hrR : r < Real.exp (-2 * c)) (hn : k + V ≤ n)
    (hExists : ∃ a < k + V, a ∉ E ∧ b ≤ |ξ a|)
    (hAvoid : zeroMaskedSequence E ξ ∉ kacFirstSmallNonzeroEvent (n + 1) ℓ b)
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * Real.sqrt ((i : ℝ) + 1)) :
    (∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)) ≤
      2 * (compactDeletedRootBudget B b c r k V ℓ + 1) := by
  calc
    _ ≤ ∑ _σ : Bool, (compactDeletedRootBudget B b c r k V ℓ + 1) := Finset.sum_le_sum
      (fun σ _ => compact_deleted_unit_phase_root_budget E ξ (α σ) (hα σ) hE hB hb hc hr hrR hn hExists hAvoid hCoeff)
    _ = _ := by simp; ring

end KacFiniteMomentLimitSet
