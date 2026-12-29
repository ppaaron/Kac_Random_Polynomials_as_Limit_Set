import KacChapterSeven.SiteLoss

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem reciprocal_shift {N j : ℕ} (hj : j < N) :
    (∑ a ∈ Finset.range N, 1/√(|(j:ℝ)-a|)) ≤ 4*√(N:ℝ) := by
  let f (a : ℕ) := 1/√(a:ℝ)
  let g (a : ℕ) := 1/√(|(j:ℝ)-a|)
  have hs (A : Finset ℕ) (p : ℕ → ℕ) (hp : Set.InjOn p (↑A : Set ℕ))
      (hn : ∀ a ∈ A, p a < N) (he : ∀ a ∈ A, g a = f (p a)) :
      ∑ a ∈ A, g a ≤ 2*√(N:ℝ) := by
    have ha : A.image p ⊆ Finset.range N := by
      intro i hi
      obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hn a h)
    rw [Finset.sum_congr rfl he,←Finset.sum_image hp]
    exact (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by
      unfold f; positivity)).trans (sum_sqrt_reciprocal N)
  let A := (Finset.range N).filter fun a => a ≤ j
  let B := (Finset.range N).filter fun a => ¬a ≤ j
  have h₁ : ∑ a ∈ A, g a ≤ 2*√(N:ℝ) := by
    refine hs A (fun a => j-a) ?_ (fun a _ => (Nat.sub_le j a).trans_lt hj) ?_
    · intro a ha b hb he
      have h := (Finset.mem_filter.mp ha).2
      have h' := (Finset.mem_filter.mp hb).2
      dsimp only at he
      omega
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    unfold f g
    rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  have h₂ : ∑ a ∈ B, g a ≤ 2*√(N:ℝ) := by
    refine hs B (fun a => a-j) ?_ ?_ ?_
    · intro a ha b hb he
      have h := (Finset.mem_filter.mp ha).2
      have h' := (Finset.mem_filter.mp hb).2
      dsimp only at he
      omega
    · exact fun a ha => (Nat.sub_le a j).trans_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    intro a ha
    have h := le_of_not_ge (Finset.mem_filter.mp ha).2
    unfold f g
    rw [Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  change ∑ a ∈ Finset.range N, g a ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun a => a ≤ j)]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem premium_sum {w τ : ℝ} (hw : 0 < w) (ht : 0 < τ) {N j : ℕ} (hj : j < N) :
    ∑ a ∈ Finset.range N, lossPremium w τ j a ≤ 4 * √(τ*w*N) := by
  refine (Finset.sum_le_sum (fun a _ => lossPremium_le hw ht j a)).trans ?_
  have h := mul_le_mul_of_nonneg_left (reciprocal_shift hj) (Real.sqrt_nonneg (τ*w))
  rw [Finset.mul_sum] at h
  simp only [←mul_div_assoc,mul_one] at h
  exact h.trans_eq (by rw [Real.sqrt_mul (by positivity : 0 ≤ τ*w)]; ring)

end KacChapterSeven
