import KacChapterSeven.SelectionCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {ι : Type}

def SeparatedIndices (S : Finset ι) (x : ι → ℕ) (M : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + M ≤ x j ∨ x j + M ≤ x i

theorem group_separated {L : ℝ} {M n : ℕ} (hm : 0 < M) :
    SeparatedIndices (groupTops L M n) id M := by
  intro i hi j hj h
  obtain ⟨k,_,u,hu,rfl⟩ := (mem_groupTops hm).mp hi
  obtain ⟨l,_,v,hv,rfl⟩ := (mem_groupTops hm).mp hj
  have ha := hu.1
  have hb := hv.1
  have h₁ := Nat.mul_le_mul_right M (Nat.succ_pos u)
  have h₂ := Nat.mul_le_mul_right M (Nat.succ_pos v)
  change 1*M ≤ (u+1)*M at h₁
  change 1*M ≤ (v+1)*M at h₂
  simp only [id_eq]
  rcases lt_trichotomy k l with he|rfl|he
  · have ht := first_strict.monotone (Nat.succ_le_of_lt he)
    rw [firstLayer] at ht
    omega
  · rcases lt_trichotomy u v with he|rfl|he
    · have ht := Nat.mul_le_mul_right M (Nat.succ_le_of_lt (Nat.succ_lt_succ he))
      rw [Nat.succ_mul] at ht
      change (u+1)*M+M ≤ (v+1)*M at ht
      omega
    · exact (h rfl).elim
    have ht := Nat.mul_le_mul_right M (Nat.succ_le_of_lt (Nat.succ_lt_succ he))
    rw [Nat.succ_mul] at ht
    change (v+1)*M+M ≤ (u+1)*M at ht
    omega
  have ht := first_strict.monotone (Nat.succ_le_of_lt he)
  rw [firstLayer] at ht
  omega

theorem SeparatedIndices.interval {S : Finset ι} {x : ι → ℕ} {M : ℕ}
    (hs : SeparatedIndices S x M) (hm : 0 < M) {a d : ℕ}
    (h : ∀ i ∈ S, a ≤ x i ∧ x i ≤ a+d) : S.card ≤ d/M+1 := by
  let y (i) := (x i-a)/M
  have ht (i) (hi : i ∈ S) (j) (hj : j ∈ S) (he : x i + M ≤ x j) : y i < y j := by
    have hh : x i-a+M*1 ≤ x j-a := by have := (h i hi).1; omega
    have hu := Nat.div_le_div_right (c:=M) hh
    rw [Nat.add_mul_div_left _ _ hm] at hu
    exact hu
  refine le_trans (Finset.card_le_card_of_injOn (s:=S) (t:=Finset.range (d/M+1)) y ?_ ?_)
    (Finset.card_range _).le
  · exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.sub_le_iff_le_add.mpr ((h i hi).2.trans_eq (Nat.add_comm _ _)))))
  intro i hi j hj he
  by_contra hn
  exact (hs i hi j hj hn).elim (fun a => (ht _ hi _ hj a).ne he)
    (fun a => (ht _ hj _ hi a).ne he.symm)

end KacChapterSeven
