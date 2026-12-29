import KacLimitSet2611.KacCouplingBlocks

/-! The finite coupling blocks partition the natural coefficient indices. -/
open Set

namespace KacLimitSet2611

def kacCouplingBlockIndex (p : Σ k : ℕ, Fin (kacCouplingBlockLength k)) : ℕ :=
  kacCouplingBlockStart p.1+p.2.val

theorem kacCouplingBlockIndex_mem (p : Σ k : ℕ, Fin (kacCouplingBlockLength k)) :
    kacCouplingBlockIndex p ∈ Ico (kacCouplingBlockStart p.1) (kacCouplingBlockStart (p.1+1)) := by
  have hmono := (kacCouplingBlockStart_strictMono (Nat.lt_succ_self p.1)).le
  have h := p.2.isLt
  unfold kacCouplingBlockLength at h
  exact ⟨Nat.le_add_right _ _, by unfold kacCouplingBlockIndex; omega⟩

theorem kacCouplingBlockIndex_bijective : Function.Bijective kacCouplingBlockIndex := by
  constructor
  · rintro ⟨k,i⟩ ⟨l,j⟩ he
    have hki := kacCouplingBlockIndex_mem ⟨k,i⟩
    have hlj := kacCouplingBlockIndex_mem ⟨l,j⟩
    have hkl : k=l := by
      rcases lt_trichotomy k l with h | h | h
      · have h' := (kacCouplingBlockStart_strictMono.monotone (Nat.succ_le_of_lt h)).trans hlj.1
        rw [he] at hki
        exact (not_lt_of_ge h' hki.2).elim
      · exact h
      · have h' := (kacCouplingBlockStart_strictMono.monotone (Nat.succ_le_of_lt h)).trans hki.1
        rw [←he] at hlj
        exact (not_lt_of_ge h' hlj.2).elim
    subst l
    change kacCouplingBlockStart k+i.val=kacCouplingBlockStart k+j.val at he
    exact congrArg (Sigma.mk k) (Fin.ext (Nat.add_left_cancel he))
  · intro n
    obtain ⟨k,hk,hn⟩ := exists_kacCouplingBlock_of_nat n
    have h : n-kacCouplingBlockStart k < kacCouplingBlockLength k := by
      unfold kacCouplingBlockLength
      omega
    exact ⟨⟨k,⟨n-kacCouplingBlockStart k,h⟩⟩,by unfold kacCouplingBlockIndex; dsimp only; omega⟩

noncomputable def kacCouplingBlockEquiv :
    (Σ k : ℕ, Fin (kacCouplingBlockLength k)) ≃ ℕ :=
  Equiv.ofBijective kacCouplingBlockIndex kacCouplingBlockIndex_bijective

noncomputable def concatenateKacCouplingBlocks (X : (k : ℕ) → Fin (kacCouplingBlockLength k) → ℝ)
    (n : ℕ) : ℝ :=
  let p := kacCouplingBlockEquiv.symm n
  X p.1 p.2

theorem concatenateKacCouplingBlocks_apply
    (X : (k : ℕ) → Fin (kacCouplingBlockLength k) → ℝ)
    (k : ℕ) (j : Fin (kacCouplingBlockLength k)) :
    concatenateKacCouplingBlocks X (kacCouplingBlockStart k+j.val)=X k j := by
  have h : kacCouplingBlockEquiv ⟨k,j⟩=kacCouplingBlockStart k+j.val := rfl
  rw [←h,concatenateKacCouplingBlocks,Equiv.symm_apply_apply]

end KacLimitSet2611
