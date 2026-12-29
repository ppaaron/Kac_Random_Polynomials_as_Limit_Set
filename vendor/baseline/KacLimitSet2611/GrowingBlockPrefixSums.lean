import KacLimitSet2611.GrowingBlockPartition

/-! Split an interval of flattened coordinates into a sum of whole blocks
and the difference of the two boundary prefixes. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem sum_range_growingBlockStart {d : ℕ → ℕ} (hd : ∀ i,0<d i)
    (X : ∀ k, Fin (d k) → ℝ) (k : ℕ) :
    ∑ j∈range (growingBlockStart d k), concatenateGrowingBlocks hd X j =
      ∑ i∈range k, ∑ j : Fin (d i),X i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [growingBlockStart_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => concatenateGrowingBlocks_apply hd X k j)

noncomputable def growingBlockPrefix {d : ℕ → ℕ} (hd : ∀ i, 0<d i)
    (X : ∀ k, Fin (d k) → ℝ) (a : ℕ) : ℝ :=
  let p := growingBlockCoordinate hd a
  ∑ j∈range p.2.val, concatenateGrowingBlocks hd X (growingBlockStart d p.1+j)

theorem sum_range_concatenateGrowingBlocks {d : ℕ → ℕ} (hd : ∀ i,0<d i)
    (X : ∀ k, Fin (d k) → ℝ) (a : ℕ) :
    ∑ j∈range a, concatenateGrowingBlocks hd X j =
      (∑ k∈range (growingBlockCoordinate hd a).1, ∑ j : Fin (d k),X k j) +
        growingBlockPrefix hd X a := by
  let p := growingBlockCoordinate hd a
  have hp : growingBlockStart d p.1+p.2.val=a := growingBlockCoordinate_spec hd a
  calc
    _ = ∑ j∈range (growingBlockStart d p.1+p.2.val), concatenateGrowingBlocks hd X j := by rw [hp]
    _ = _ := by rw [Finset.sum_range_add,sum_range_growingBlockStart]; rfl

theorem sum_Ico_concatenateGrowingBlocks {d : ℕ → ℕ} (hd : ∀ i,0<d i)
    (X : ∀ k, Fin (d k) → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j∈Finset.Ico a b, concatenateGrowingBlocks hd X j =
      (∑ k∈Finset.Ico (growingBlockCoordinate hd a).1 (growingBlockCoordinate hd b).1,
        ∑ j : Fin (d k),X k j) +
        (growingBlockPrefix hd X b-growingBlockPrefix hd X a) := by
  have hmono := growingBlockCoordinate_monotone hd hab
  rw [Finset.sum_Ico_eq_sub _ hab,sum_range_concatenateGrowingBlocks,sum_range_concatenateGrowingBlocks,
    Finset.sum_Ico_eq_sub _ hmono]
  ring

theorem abs_growingBlockPrefix_le {d : ℕ → ℕ} (hd : ∀ i,0<d i)
    (X : ∀ k, Fin (d k) → ℝ) {a : ℕ} {M : ℝ} (hM : 0≤M)
    (h : ∀ j < a, |concatenateGrowingBlocks hd X j| ≤ M) :
    |growingBlockPrefix hd X a| ≤ ((d (growingBlockCoordinate hd a).1):ℝ)*M := by
  let p := growingBlockCoordinate hd a
  have hp : growingBlockStart d p.1+p.2.val=a := growingBlockCoordinate_spec hd a
  change |∑ j∈range p.2.val, concatenateGrowingBlocks hd X (growingBlockStart d p.1+j)| ≤
    (d p.1:ℝ)*M
  calc
    _ ≤ ∑ j∈range p.2.val, |concatenateGrowingBlocks hd X (growingBlockStart d p.1+j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈range p.2.val, M := by
      apply Finset.sum_le_sum
      intro j hj
      exact h _ ((Nat.add_lt_add_left (mem_range.mp hj) _).trans_eq hp)
    _ = (p.2.val:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.2.isLt.le) hM

theorem sum_Ico_growingBlockLength {d : ℕ → ℕ} {u v : ℕ} (huv : u≤v) :
    ∑ k∈Finset.Ico u v,(d k:ℝ) = (growingBlockStart d v:ℝ)-(growingBlockStart d u:ℝ) := by
  rw [Finset.sum_Ico_eq_sub _ huv]
  simp only [growingBlockStart,Nat.cast_sum]

end KacLimitSet2611

