import KacFiniteMomentLimitSet.LinearCoefficientJetSmallBox
import KacFiniteMomentLimitSet.PhysicalDyadicNonzeroDecomposition
import KacFiniteMomentLimitSet.GeometricBlockWeights

set_option autoImplicit false

open Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem linear_jet_small_box_subset_prefix_or_upper_blocks
    {Ω : Type*} {d : ℕ} (X : ℕ → Ω → ℝ) (b : Fin d → ℕ → ℝ) (a : Fin d → ℝ)
    (n cut N u : ℕ) (hCut : 1 ≤ cut) (hCutN : cut ≤ n + 1) (hCover : n + 1 ≤ 2 ^ N)
    {β ε₀ ε₁ : ℝ} (hβ : 0 < β) (hε₁ : 0 ≤ ε₁) (hTol : ε₀ + (1 / 8) * ε₁ ≤ ε₁) :
    {ω | ∀ j, |linearCoefficientJet b (Finset.range (n + 1)) (fun i => X i ω) j - a j| ≤ ε₀} ⊆
      {ω | ∀ j, |linearCoefficientJet b (Finset.range cut) (fun i => X i ω) j - a j| ≤ ε₁} ∪
      ⋃ v : Fin d × Fin N, {ω | geometricBlockWeight β u v.2 * ε₁ ≤
        |linearCoefficientJet b (Finset.Ico cut (n + 1) ∩ physicalDyadicBlock v.2) (fun i => X i ω) v.1|} := by
  have hDisjoint : Disjoint (Finset.range cut) (Finset.Ico cut (n + 1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi₁ hi₂
    have h₁ := Finset.mem_range.mp hi₁
    have h₂ := Finset.mem_Ico.mp hi₂
    omega
  have hUnion : Finset.range cut ∪ Finset.Ico cut (n + 1) = Finset.range (n + 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hSum (ω : Ω) (j : Fin d) : linearCoefficientJet b (Finset.range (n + 1)) (fun i => X i ω) j =
      linearCoefficientJet b (Finset.range cut) (fun i => X i ω) j +
        linearCoefficientJet b (Finset.Ico cut (n + 1)) (fun i => X i ω) j := by
    change (∑ i ∈ Finset.range (n + 1), b j i * X i ω) = _
    rw [← hUnion]
    exact Finset.sum_union hDisjoint
  have hZero : 0 ∉ Finset.Ico cut (n + 1) := by
    simp only [Finset.mem_Ico]
    omega
  have hUpperCover : Finset.Ico cut (n + 1) ⊆ Finset.range (2 ^ N) := by
    intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hCover)
  intro ω hFull
  by_cases hPrefix : ∀ j, |linearCoefficientJet b (Finset.range cut) (fun i => X i ω) j - a j| ≤ ε₁
  · exact Or.inl hPrefix
  · apply Or.inr
    by_contra hNoTail
    apply hPrefix
    intro j
    have hEach (k : ℕ) (hk : k ∈ Finset.range N) :
        |linearCoefficientJet b (Finset.Ico cut (n + 1) ∩ physicalDyadicBlock k) (fun i => X i ω) j| ≤
          geometricBlockWeight β u k * ε₁ := by
      have hNot : ¬ geometricBlockWeight β u k * ε₁ ≤
          |linearCoefficientJet b (Finset.Ico cut (n + 1) ∩ physicalDyadicBlock k) (fun i => X i ω) j| := by
        intro h
        exact hNoTail (Set.mem_iUnion.mpr ⟨(j, ⟨k, Finset.mem_range.mp hk⟩), h⟩)
      exact (lt_of_not_ge hNot).le
    have hUpper : |linearCoefficientJet b (Finset.Ico cut (n + 1)) (fun i => X i ω) j| ≤ (1 / 8) * ε₁ := by
      have hDecomp := sum_eq_sum_physicalDyadicBlocks_of_zero_not_mem (fun i => b j i * X i ω)
        (Finset.Ico cut (n + 1)) hZero hUpperCover
      change linearCoefficientJet b (Finset.Ico cut (n + 1)) (fun i => X i ω) j =
        ∑ k ∈ Finset.range N, linearCoefficientJet b (Finset.Ico cut (n + 1) ∩ physicalDyadicBlock k) (fun i => X i ω) j at hDecomp
      calc
        _ ≤ ∑ k ∈ Finset.range N, |linearCoefficientJet b (Finset.Ico cut (n + 1) ∩ physicalDyadicBlock k) (fun i => X i ω) j| := by
          rw [hDecomp]
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, geometricBlockWeight β u k * ε₁ := Finset.sum_le_sum hEach
        _ = (∑ k ∈ Finset.range N, geometricBlockWeight β u k) * ε₁ := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (geometricBlockWeight_row_sum hβ _ _) hε₁
    have hIdentity : linearCoefficientJet b (Finset.range cut) (fun i => X i ω) j - a j =
        (linearCoefficientJet b (Finset.range (n + 1)) (fun i => X i ω) j - a j) -
          linearCoefficientJet b (Finset.Ico cut (n + 1)) (fun i => X i ω) j := by rw [hSum]; ring
    calc
      _ ≤ |linearCoefficientJet b (Finset.range (n + 1)) (fun i => X i ω) j - a j| +
          |linearCoefficientJet b (Finset.Ico cut (n + 1)) (fun i => X i ω) j| := by
        rw [hIdentity]
        simpa only [Real.norm_eq_abs] using norm_sub_le
          (linearCoefficientJet b (Finset.range (n + 1)) (fun i => X i ω) j - a j)
          (linearCoefficientJet b (Finset.Ico cut (n + 1)) (fun i => X i ω) j)
      _ ≤ ε₀ + (1 / 8) * ε₁ := add_le_add (hFull j) hUpper
      _ ≤ ε₁ := hTol

end KacFiniteMomentLimitSet
