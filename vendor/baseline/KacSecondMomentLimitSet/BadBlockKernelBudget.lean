import KacSecondMomentLimitSet.GoodBlockBounds
import KacSecondMomentLimitSet.ExponentialLatticeSum

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem weighted_exponential_kernel_away {A W w d : ℝ} (hA : A ≤ Real.exp W)
    (hDistance : 2 * (w + W) ≤ d) :
    A * Real.exp (-d) ≤ Real.exp (-w) * Real.exp (-(1 / 2 : ℝ) * d) := by
  calc
    _ ≤ Real.exp W * Real.exp (-d) := mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hDistance])

theorem lattice_bad_block_kernel_budget (S B : Finset (Bool × ℕ)) (A W : (Bool × ℕ) → ℝ)
    {τ L w cut x : ℝ} (hL : 0 < L) (hCut : 0 ≤ cut)
    (hSmall : ∀ i ∈ S, i ∉ B → A i ≤ cut)
    (hAmplitude : ∀ i ∈ B, A i ≤ Real.exp (W i))
    (hDistance : ∀ i ∈ B, 2 * (w + W i) ≤ |x - (τ + L * (i.2 : ℝ))|) :
    (∑ i ∈ S, A i * Real.exp (-|x - (τ + L * (i.2 : ℝ))|)) ≤
      cut * (2 * Real.exp L * (1 + 2 / L)) +
        Real.exp (-w) * (2 * Real.exp ((1 / 2 : ℝ) * L) * (1 + 2 / ((1 / 2 : ℝ) * L))) := by
  have hOne (i : Bool × ℕ) (hi : i ∈ S) :
      A i * Real.exp (-|x - (τ + L * (i.2 : ℝ))|) ≤
        cut * Real.exp (-|x - (τ + L * (i.2 : ℝ))|) +
          Real.exp (-w) * Real.exp (-(1 / 2 : ℝ) * |x - (τ + L * (i.2 : ℝ))|) := by
    by_cases hBad : i ∈ B
    · exact (weighted_exponential_kernel_away (hAmplitude i hBad) (hDistance i hBad)).trans
        (le_add_of_nonneg_left (by positivity))
    · exact (mul_le_mul_of_nonneg_right (hSmall i hi hBad) (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (by positivity))
  have hLatticeOne : (∑ i ∈ S, Real.exp (-|x - (τ + L * (i.2 : ℝ))|)) ≤
      2 * Real.exp L * (1 + 2 / L) := by
    simpa only [sub_add_eq_sub_sub, neg_one_mul, one_mul] using
      signed_finite_exponential_lattice_sum S (by norm_num : (0 : ℝ) < 1) hL (x - τ)
  have hLatticeHalf : (∑ i ∈ S, Real.exp (-(1 / 2 : ℝ) * |x - (τ + L * (i.2 : ℝ))|)) ≤
      2 * Real.exp ((1 / 2 : ℝ) * L) * (1 + 2 / ((1 / 2 : ℝ) * L)) := by
    simpa only [sub_add_eq_sub_sub] using
      signed_finite_exponential_lattice_sum S (by norm_num : (0 : ℝ) < 1 / 2) hL (x - τ)
  calc
    _ ≤ ∑ i ∈ S, (cut * Real.exp (-|x - (τ + L * (i.2 : ℝ))|) +
      Real.exp (-w) * Real.exp (-(1 / 2 : ℝ) * |x - (τ + L * (i.2 : ℝ))|)) := sum_le_sum hOne
    _ = cut * (∑ i ∈ S, Real.exp (-|x - (τ + L * (i.2 : ℝ))|)) +
        Real.exp (-w) * (∑ i ∈ S, Real.exp (-(1 / 2 : ℝ) * |x - (τ + L * (i.2 : ℝ))|)) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hLatticeOne hCut)
      (mul_le_mul_of_nonneg_left hLatticeHalf (Real.exp_pos _).le)

end KacSecondMomentLimitSet
