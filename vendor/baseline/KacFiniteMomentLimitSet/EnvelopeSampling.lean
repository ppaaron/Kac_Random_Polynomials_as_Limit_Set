import KacFiniteMomentLimitSet.ExponentialSumRank

set_option autoImplicit false

/-! Geometric samples and entry estimates in the power-envelope rank proof. -/

open Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def envelopePoint (s d : ℝ) (i : ℕ) : ℝ := Real.exp (s + d * i)
noncomputable def envelopeWeight (s d : ℝ) (i : ℕ) : ℝ := Real.exp ((s + d * i) / 4)

theorem envelopePoint_pos (s d : ℝ) (i : ℕ) : 0 < envelopePoint s d i := Real.exp_pos _
theorem envelopeWeight_pos (s d : ℝ) (i : ℕ) : 0 < envelopeWeight s d i := Real.exp_pos _

theorem envelope_weight_power_identity (s d : ℝ) (i j : ℕ) :
    envelopeWeight s d i * envelopeWeight s d j * (envelopePoint s d j) ^ (-(1 / 2 : ℝ)) =
      Real.exp (-(d * ((j : ℝ) - (i : ℝ))) / 4) := by
  unfold envelopeWeight envelopePoint
  rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem envelope_diagonal_power_identity (s d : ℝ) (i : ℕ) :
    envelopeWeight s d i * envelopeWeight s d i * (2 * envelopePoint s d i) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (envelopePoint_pos s d i).le]
  calc
    _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (envelopeWeight s d i * envelopeWeight s d i * (envelopePoint s d i) ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [envelope_weight_power_identity]; simp

theorem envelope_diagonal_lower (s d : ℝ) (L : ℝ → ℝ) (i : ℕ)
    {α : ℝ} (hα : 0 ≤ α)
    (hL : α * (2 * envelopePoint s d i) ^ (-(1 / 2 : ℝ)) ≤ |L (2 * envelopePoint s d i)|) :
    α / 2 ≤ |envelopeWeight s d i * envelopeWeight s d i *
      L (envelopePoint s d i + envelopePoint s d i)| := by
  have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hw := envelopeWeight_pos s d i
  calc
    _ ≤ α * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by nlinarith only [mul_le_mul_of_nonneg_left hpow hα]
    _ = envelopeWeight s d i * envelopeWeight s d i *
        (α * (2 * envelopePoint s d i) ^ (-(1 / 2 : ℝ))) := by
      rw [← envelope_diagonal_power_identity s d i]
      ring
    _ ≤ envelopeWeight s d i * envelopeWeight s d i * |L (2 * envelopePoint s d i)| :=
      mul_le_mul_of_nonneg_left hL (mul_pos hw hw).le
    _ = _ := by
      rw [show envelopePoint s d i + envelopePoint s d i = 2 * envelopePoint s d i by ring,
        abs_mul, abs_mul, abs_of_pos hw]

theorem envelope_upper_ordered (s d : ℝ) (L : ℝ → ℝ) (i j : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (hij : i ≤ j)
    (hL : |L (envelopePoint s d i + envelopePoint s d j)| ≤
      β * (envelopePoint s d i + envelopePoint s d j) ^ (-(1 / 2 : ℝ))) :
    |envelopeWeight s d i * envelopeWeight s d j * L (envelopePoint s d i + envelopePoint s d j)| ≤
      β * Real.exp (-d / 4) ^ (j - i) := by
  have hwi := envelopeWeight_pos s d i
  have hwj := envelopeWeight_pos s d j
  have hPow : (envelopePoint s d i + envelopePoint s d j) ^ (-(1 / 2 : ℝ)) ≤
      (envelopePoint s d j) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (envelopePoint_pos s d j)
      (by linarith [envelopePoint_pos s d i]) (by norm_num)
  rw [abs_mul, abs_mul, abs_of_pos hwi, abs_of_pos hwj]
  calc
    _ ≤ envelopeWeight s d i * envelopeWeight s d j *
        (β * (envelopePoint s d j) ^ (-(1 / 2 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (hL.trans (mul_le_mul_of_nonneg_left hPow hβ)) (mul_pos hwi hwj).le
    _ = β * (envelopeWeight s d i * envelopeWeight s d j *
        (envelopePoint s d j) ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by
      rw [envelope_weight_power_identity, ← Real.exp_nat_mul]
      congr 1
      congr 1
      rw [Nat.cast_sub hij]
      ring

theorem envelope_sample_interval {k : ℕ} {a b d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hab : a * Real.exp (d * k) ≤ b)
    (i j : Fin (k + 1)) :
    envelopePoint (Real.log (a / 2)) d i.val + envelopePoint (Real.log (a / 2)) d j.val ∈ Icc a b := by
  have hp (l : Fin (k + 1)) : envelopePoint (Real.log (a / 2)) d l.val =
      (a / 2) * Real.exp (d * l.val) := by
    rw [envelopePoint, Real.exp_add, Real.exp_log (by positivity)]
  have hb (l : Fin (k + 1)) : a / 2 ≤ envelopePoint (Real.log (a / 2)) d l.val ∧
      envelopePoint (Real.log (a / 2)) d l.val ≤ (a / 2) * Real.exp (d * k) := by
    rw [hp l]
    have hlk : l.val ≤ k := by omega
    have hlow : 1 ≤ Real.exp (d * l.val) := Real.one_le_exp_iff.mpr (by positivity)
    have hhigh : Real.exp (d * l.val) ≤ Real.exp (d * k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlk) hd)
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hlow (show 0 ≤ a / 2 by positivity)]
    · exact mul_le_mul_of_nonneg_left hhigh (by positivity)
  constructor <;> nlinarith only [(hb i).1, (hb i).2, (hb j).1, (hb j).2, hab]

end KacFiniteMomentLimitSet
