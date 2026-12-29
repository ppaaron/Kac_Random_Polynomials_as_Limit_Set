import KacSecondMomentLimitSet.EndpointPowerNodes

set_option autoImplicit false

open Finset

namespace KacSecondMomentLimitSet

noncomputable def endpointAnchorOffset (d : ℕ) (a : ℝ) (i : Fin d) : ℝ :=
  a + (i.val : ℝ) / (5 * ((d - 1 : ℕ) : ℝ))

theorem endpointAnchorOffset_bounds {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a) (haUpper : a ≤ 7 / 5)
    (i : Fin d) : 0 ≤ endpointAnchorOffset d a i ∧ endpointAnchorOffset d a i ≤ 8 / 5 := by
  have hPrev : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hIndex : (i.val : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val ≤ d - 1 by omega)
  have hRatio : (i.val : ℝ) / (5 * ((d - 1 : ℕ) : ℝ)) ≤ 1 / 5 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * ((d - 1 : ℕ) : ℝ))).mpr
    linarith only [hIndex]
  have hNonneg : (0 : ℝ) ≤ (i.val : ℝ) / (5 * ((d - 1 : ℕ) : ℝ)) := by positivity
  dsimp only [endpointAnchorOffset]
  exact ⟨add_nonneg ha hNonneg, by linarith only [haUpper, hRatio]⟩

theorem endpointAnchorOffset_separation {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (i j : Fin d) :
    (1 / (5 * (d : ℝ))) * |(i.val : ℝ) - (j.val : ℝ)| ≤
      |endpointAnchorOffset d a i - endpointAnchorOffset d a j| := by
  have hPrev : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hPrevLe : ((d - 1 : ℕ) : ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le d 1)
  have hRatio := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 5 * ((d - 1 : ℕ) : ℝ))
    (mul_le_mul_of_nonneg_left hPrevLe (by norm_num : (0 : ℝ) ≤ 5))
  have hDiff : endpointAnchorOffset d a i - endpointAnchorOffset d a j =
      ((i.val : ℝ) - (j.val : ℝ)) / (5 * ((d - 1 : ℕ) : ℝ)) := by unfold endpointAnchorOffset; ring
  rw [hDiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * ((d - 1 : ℕ) : ℝ))]
  exact (mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)).trans_eq (by ring)

def endpointEvenBlockWidth (m d : ℕ) : ℕ := 2 * (m / (2 * d))

theorem endpointEvenBlockWidth_budget {d m : ℕ} (hd : 2 ≤ d) (hm : 4 * d ≤ m) :
    4 ≤ endpointEvenBlockWidth m d ∧ endpointEvenBlockWidth m d * d ≤ m ∧
      m ≤ 2 * endpointEvenBlockWidth m d * d := by
  have hDen : 0 < 2 * d := by omega
  have hBase : 2 ≤ m / (2 * d) := (Nat.le_div_iff_mul_le hDen).mpr (by nlinarith only [hm])
  have hLower : endpointEvenBlockWidth m d * d ≤ m := by
    have hh := Nat.div_mul_le_self m (2 * d)
    dsimp only [endpointEvenBlockWidth]
    nlinarith only [hh]
  have hQ : 4 ≤ endpointEvenBlockWidth m d := by dsimp only [endpointEvenBlockWidth]; omega
  have hMod := Nat.mod_lt m hDen
  have hDiv := Nat.div_add_mod m (2 * d)
  have hSmall : 2 * d ≤ endpointEvenBlockWidth m d * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨hQ, hLower, ?_⟩
  dsimp only [endpointEvenBlockWidth] at hSmall ⊢
  nlinarith only [hDiv, hMod, hSmall]

def endpointBlockIndex {q d : ℕ} (p : Fin q × Fin d) : ℕ := p.1.val + q * p.2.val

theorem endpointBlockIndex_injective (q d : ℕ) : Function.Injective (endpointBlockIndex (q := q) (d := d)) := by
  intro p r h
  have hEq : p.1.val + q * p.2.val = r.1.val + q * r.2.val := h
  have hQ : 0 < q := (Nat.zero_le _).trans_lt p.1.isLt
  have hFirst : p.1.val = r.1.val := by
    have hh := congrArg (fun n : ℕ => n % q) hEq
    simpa only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_eq_of_lt p.1.isLt,
      Nat.mod_eq_of_lt r.1.isLt] using hh
  have hSecond : p.2.val = r.2.val := by
    have hMul : q * p.2.val = q * r.2.val := by omega
    exact mul_left_cancel₀ hQ.ne' hMul
  exact Prod.ext (Fin.ext hFirst) (Fin.ext hSecond)

theorem endpointBlockIndex_lt {q d : ℕ} (p : Fin q × Fin d) : endpointBlockIndex p < q * d := by
  have hp := p.1.isLt
  have hj := p.2.isLt
  dsimp only [endpointBlockIndex]
  have hMul := Nat.mul_le_mul_left q hj
  nlinarith only [hp, hMul]

end KacSecondMomentLimitSet
