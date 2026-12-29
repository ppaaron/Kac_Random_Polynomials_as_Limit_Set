import KacChapterSeven.JetPrefixTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def signBreaks (P : ℝ[X]) :=
  P.roots.toFinset.image (fun x => ⌊x⌋₊) ∪ P.roots.toFinset.image (fun x => ⌊x⌋₊-1)

def stepPolarity (P : ℝ[X]) (i : ℕ) : ℝ :=
  if P.eval (i:ℝ) < 0 then -1 else 1

theorem polarity_abs (P : ℝ[X]) (i : ℕ) : |stepPolarity P i| = 1 := by
  unfold stepPolarity
  split <;> norm_num

theorem polarity_action (P : ℝ[X]) (i : ℕ) :
    |P.eval (i:ℝ)| = stepPolarity P i * P.eval (i:ℝ) := by
  unfold stepPolarity
  split_ifs with h
  · rw [abs_of_neg h,neg_one_mul]
  · rw [abs_of_nonneg (not_lt.mp h),one_mul]

theorem signBreaks_card (P : ℝ[X]) : (signBreaks P).card ≤ 2*P.natDegree := by
  have h := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans h)
    (Finset.card_image_le.trans h))

theorem signBreaks_mem {P : ℝ[X]} (hp : P ≠ 0) {i : ℕ}
    (h : (0:ℝ) ∈ (fun x => P.eval x) '' Icc (i:ℝ) ↑(i+1:ℕ)) : i ∈ signBreaks P := by
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := h
  have hxr := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (show P.IsRoot x from hx))
  have h₁ := Nat.le_floor hl
  have h₂ := Nat.floor_le_of_le hu
  rw [signBreaks,Finset.mem_union]
  rcases h₁.eq_or_lt with h | h
  · exact Or.inl (Finset.mem_image.mpr ⟨x,hxr,h.symm⟩)
  exact Or.inr (Finset.mem_image.mpr ⟨x,hxr,show ⌊x⌋₊ - 1 = i by omega⟩)

theorem signBreaks_change {P : ℝ[X]} {i : ℕ} (h : stepPolarity P i ≠ stepPolarity P (i+1)) :
    i ∈ signBreaks P := by
  have hp : P ≠ 0 := by rintro rfl; simp [stepPolarity] at h
  have hi : (i:ℝ) ≤ ↑(i+1:ℕ) := by exact_mod_cast Nat.le_succ i
  apply signBreaks_mem hp
  unfold stepPolarity at h
  split_ifs at h with h₁ h₂ h₃
  · contradiction
  · exact intermediate_value_Icc hi P.continuous.continuousOn ⟨h₁.le,not_lt.mp h₂⟩
  · exact intermediate_value_Icc' hi P.continuous.continuousOn ⟨h₃.le,not_lt.mp h₁⟩
  · contradiction

end KacChapterSeven
