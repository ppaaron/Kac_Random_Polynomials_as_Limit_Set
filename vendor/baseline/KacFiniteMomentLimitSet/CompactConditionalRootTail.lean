import KacFiniteMomentLimitSet.CompactSignedRootBudget
import KacFiniteMomentLimitSet.FiniteFreeAnchorProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2800000 in
theorem independent_compact_root_tail_after_revealing
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (F : Ω → ℕ → ℝ) (E : Finset ℕ) (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {n k V ℓ : ℕ} {B b c r q η : ℝ}
    (hE : E.card ≤ k) (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hrR : r < Real.exp (-2 * c)) (hn : k + V ≤ n)
    (hq : 0 ≤ q) (hqOne : q ≤ 1) (hηOne : η ≤ 1)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hF : ∀ ω i, i ≤ n → i ∉ E → F ω i = X i ω)
    (hRatio : ∀ j < n + 1, j ∉ E →
      P.real {ω | X j ω ≠ 0 ∧ |X j ω| < b} ≤ q * P.real {ω | X j ω ≠ 0})
    (hAnchor : ∀ i, i ∉ E → P.real {ω | |X i ω| < b} ≤ 1 - η) :
    P.real {ω | 2 * (compactDeletedRootBudget B b c r k V ℓ + 1) <
      ∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * F ω i) n) (Icc 0 r) : ℝ)} ≤
      q ^ ℓ + (1 - η) ^ V := by
  classical
  let Bad := {ω | 2 * (compactDeletedRootBudget B b c r k V ℓ + 1) <
    ∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * F ω i) n) (Icc 0 r) : ℝ)}
  let Good := {ω | ∀ i, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1)}
  let Small := (fun ω i => zeroMaskedCoefficientArray X E i ω) ⁻¹' kacFirstSmallNonzeroEvent (n + 1) ℓ b
  let NoAnchor := {ω | ¬∃ a < k + V, a ∉ E ∧ b ≤ |X a ω|}
  have hGood : ∀ᵐ ω ∂P, ω ∈ Good := ae_all_iff.mpr hBound
  have hEq : (Bad ∩ Good : Set Ω) =ᵐ[P] Bad := by
    filter_upwards [hGood] with ω hω
    apply propext
    exact ⟨And.left, fun h => ⟨h, hω⟩⟩
  have hSub : Bad ∩ Good ⊆ Small ∪ NoAnchor := by
    intro ω hω
    by_cases hS : ω ∈ Small
    · exact Or.inl hS
    · by_cases hA : ω ∈ NoAnchor
      · exact Or.inr hA
      · exfalso
        have hSome : ∃ a < k + V, a ∉ E ∧ b ≤ |X a ω| := not_not.mp hA
        have hExistsF : ∃ a < k + V, a ∉ E ∧ b ≤ |F ω a| := by
          obtain ⟨a, ha, hOut, hStrong⟩ := hSome
          exact ⟨a, ha, hOut, by simpa only [hF ω a (ha.le.trans hn) hOut] using hStrong⟩
        have hAbs (i : ℕ) (hi : i < n + 1) :
            |zeroMaskedSequence E (F ω) i| = |zeroMaskedCoefficientArray X E i ω| := by
          by_cases hiE : i ∈ E
          · simp only [zeroMaskedSequence, zeroMaskedCoefficientArray, if_pos hiE]
          · simp only [zeroMaskedSequence, zeroMaskedCoefficientArray, if_neg hiE, hF ω i (by omega) hiE]
        have hAvoid : zeroMaskedSequence E (F ω) ∉ kacFirstSmallNonzeroEvent (n + 1) ℓ b := by
          intro h
          exact hS ((kacFirstSmallNonzeroEvent_congr_abs hAbs).mp h)
        have hCoeff : ∀ i ≤ n, i ∉ E → |F ω i| ≤ B * Real.sqrt ((i : ℝ) + 1) := by
          intro i hi hiE
          rw [hF ω i hi hiE]
          exact hω.2 i
        have hRoot := compact_deleted_signed_root_budget E (F ω) α hα hE hB hb hc hr hrR hn hExistsF hAvoid hCoeff
        exact (not_lt_of_ge hRoot) hω.1
  have hSmall := masked_first_small_nonzero_real_bound X hX hInd E (n + 1) ℓ b hq hqOne hRatio
  have hNoAnchor := early_free_anchor_failure_bound X hInd E k V hE b hηOne hAnchor
  change P.real Bad ≤ _
  rw [← measureReal_congr hEq]
  exact (measureReal_mono hSub).trans ((measureReal_union_le Small NoAnchor).trans (add_le_add hSmall hNoAnchor))

end KacFiniteMomentLimitSet
