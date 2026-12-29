import Mathlib

/-! Positive finite block lengths give a partition of the coefficient
indices, with an explicit map in both directions. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

def growingBlockStart (d : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i∈range k,d i

@[simp] theorem growingBlockStart_zero (d : ℕ → ℕ) : growingBlockStart d 0=0 := by
  simp [growingBlockStart]

theorem growingBlockStart_succ (d : ℕ → ℕ) (k : ℕ) :
    growingBlockStart d (k+1)=growingBlockStart d k+d k :=
  Finset.sum_range_succ _ _

theorem growingBlockStart_strictMono {d : ℕ → ℕ} (hd : ∀ i, 0<d i) :
    StrictMono (growingBlockStart d) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [growingBlockStart_succ]
  exact Nat.lt_add_of_pos_right (hd k)

theorem le_growingBlockStart {d : ℕ → ℕ} (hd : ∀ i, 0<d i) (k : ℕ) :
    k ≤ growingBlockStart d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [growingBlockStart_succ]
    have h := hd k
    omega

theorem exists_growingBlock {d : ℕ → ℕ} (hd : ∀ i, 0<d i) (n : ℕ) :
    ∃ k, n∈Set.Ico (growingBlockStart d k) (growingBlockStart d (k+1)) := by
  induction n with
  | zero =>
    exact ⟨0,by simp [growingBlockStart_succ,hd]⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    rcases lt_or_ge (n+1) (growingBlockStart d (k+1)) with hn | hn
    · exact ⟨k,hk.trans (Nat.le_succ _),hn⟩
    · have he : n+1=growingBlockStart d (k+1) := by omega
      exact ⟨k+1,he.symm.le,he.trans_lt (growingBlockStart_strictMono hd (Nat.lt_succ_self _))⟩

def growingBlockIndex (d : ℕ → ℕ) (p : Σ k, Fin (d k)) : ℕ :=
  growingBlockStart d p.1+p.2.val

theorem growingBlockIndex_mem {d : ℕ → ℕ} (p : Σ k, Fin (d k)) :
    growingBlockIndex d p∈Set.Ico (growingBlockStart d p.1) (growingBlockStart d (p.1+1)) := by
  rw [growingBlockStart_succ]
  refine ⟨Nat.le_add_right ..,?_⟩
  exact Nat.add_lt_add_left p.2.isLt _

theorem growingBlockIndex_bijective {d : ℕ → ℕ} (hd : ∀ i, 0<d i) :
    Function.Bijective (growingBlockIndex d) := by
  constructor
  · rintro ⟨k,i⟩ ⟨l,j⟩ he
    have hki := growingBlockIndex_mem ⟨k,i⟩
    have hlj := growingBlockIndex_mem ⟨l,j⟩
    have hm := growingBlockStart_strictMono hd
    have hEq : k=l := by
      rcases lt_trichotomy k l with h | h | h
      · have h' := (hm.monotone (Nat.succ_le_of_lt h)).trans hlj.1
        rw [he] at hki
        exact (not_lt_of_ge h' hki.2).elim
      · exact h
      · have h' := (hm.monotone (Nat.succ_le_of_lt h)).trans hki.1
        rw [←he] at hlj
        exact (not_lt_of_ge h' hlj.2).elim
    subst l
    change growingBlockStart d k+i.val=growingBlockStart d k+j.val at he
    exact congrArg (Sigma.mk k) (Fin.ext (Nat.add_left_cancel he))
  · intro n
    obtain ⟨k,hk,hn⟩ := exists_growingBlock hd n
    rw [growingBlockStart_succ] at hn
    have h : n-growingBlockStart d k < d k := by omega
    refine ⟨⟨k,⟨n-growingBlockStart d k,h⟩⟩,?_⟩
    change growingBlockStart d k + (n-growingBlockStart d k)=n
    omega

noncomputable def growingBlockEquiv {d : ℕ → ℕ} (hd : ∀ i, 0<d i) : (Σ k,Fin (d k)) ≃ ℕ :=
  Equiv.ofBijective (growingBlockIndex d) (growingBlockIndex_bijective hd)

noncomputable def growingBlockCoordinate {d : ℕ → ℕ} (hd : ∀ i, 0<d i) (n : ℕ) :
    Σ k,Fin (d k) := (growingBlockEquiv hd).symm n

theorem growingBlockCoordinate_spec {d : ℕ → ℕ} (hd : ∀ i, 0<d i) (n : ℕ) :
    growingBlockIndex d (growingBlockCoordinate hd n)=n :=
  (growingBlockEquiv hd).apply_symm_apply n

theorem growingBlockCoordinate_monotone {d : ℕ → ℕ} (hd : ∀ i, 0<d i) :
    Monotone (fun n => (growingBlockCoordinate hd n).1) := by
  intro a b hab
  have ha := growingBlockIndex_mem (growingBlockCoordinate hd a)
  have hb := growingBlockIndex_mem (growingBlockCoordinate hd b)
  rw [growingBlockCoordinate_spec] at ha hb
  apply le_of_not_gt
  intro h
  have hx := (growingBlockStart_strictMono hd).monotone (Nat.succ_le_of_lt h)
  exact (not_lt_of_ge ha.1) ((hab.trans_lt hb.2).trans_le hx)

noncomputable def concatenateGrowingBlocks {d : ℕ → ℕ} (hd : ∀ i, 0<d i)
    (x : ∀ k, Fin (d k) → ℝ) (n : ℕ) : ℝ :=
  let p := growingBlockCoordinate hd n
  x p.1 p.2

theorem concatenateGrowingBlocks_apply {d : ℕ → ℕ} (hd : ∀ i, 0<d i)
    (x : ∀ k, Fin (d k) → ℝ) (k : ℕ) (j : Fin (d k)) :
    concatenateGrowingBlocks hd x (growingBlockStart d k+j.val)=x k j := by
  have he : growingBlockEquiv hd ⟨k,j⟩=growingBlockStart d k+j.val := rfl
  rw [←he,concatenateGrowingBlocks,growingBlockCoordinate,Equiv.symm_apply_apply]

end KacLimitSet2611

