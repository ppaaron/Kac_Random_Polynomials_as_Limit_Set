import KacFiniteMomentLimitSet.NormalizedComplexAbel
import KacFiniteMomentLimitSet.LocalBlockIntervalGeometry

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def localCouplingSlope (A s u : ℝ) (d : ℕ) : ℝ :=
  2 * Real.sqrt (A * (d : ℝ) ^ (-s) * u)

noncomputable def localCouplingIntercept (A s B u : ℝ) (d : ℕ) : ℝ :=
  localCouplingSlope A s u d * Real.sqrt (d : ℝ) +
    64 * Real.sqrt (d : ℝ) * u + 2 * partialBlockThreshold B u d

theorem coefficientIntervalThreshold_affine_sqrt {A s B u : ℝ} {d a b : ℕ}
    (hA : 0 ≤ A) (hu : 0 ≤ u) :
    coefficientIntervalThreshold A s B u d a b ≤
      localCouplingSlope A s u d * Real.sqrt ((b - a : ℕ) : ℝ) + localCouplingIntercept A s B u d := by
  have hProd : 0 ≤ A * (d : ℝ) ^ (-s) * u := by positivity
  have hRoot : Real.sqrt (((b - a : ℕ) : ℝ) + d) ≤
      Real.sqrt (((b - a : ℕ) : ℝ)) + Real.sqrt (d : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (b - a)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d),
      mul_nonneg (Real.sqrt_nonneg (((b - a : ℕ) : ℝ))) (Real.sqrt_nonneg (d : ℝ))]
  have hScale := mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg (A * (d : ℝ) ^ (-s) * u))
  unfold coefficientIntervalThreshold localCouplingIntercept localCouplingSlope
  rw [show A * (((b - a : ℕ) : ℝ) + d) * (d : ℝ) ^ (-s) * u =
    (A * (d : ℝ) ^ (-s) * u) * (((b - a : ℕ) : ℝ) + d) by ring, Real.sqrt_mul hProd]
  nlinarith only [hScale]

theorem reverse_prefix_eq_coefficient_interval (f : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n + 1) :
    (∑ j ∈ range k, f (n - j)) = ∑ i ∈ Ico (n + 1 - k) (n + 1), f i := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_reflect f 0 hk, Nat.sub_zero]

theorem coupled_row_complex_error {f : ℕ → ℝ} {N n d : ℕ} {A s B u : ℝ}
    (hn : n + 1 ≤ N) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u)
    (hIntervals : ∀ a ≤ N, ∀ b ≤ N, a ≤ b →
      |∑ i ∈ Ico a b, f i| ≤ coefficientIntervalThreshold A s B u d a b)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖(Complex.cosh z)⁻¹ * ∑ j ∈ range (n + 1), (f (n - j) : ℂ) * Complex.tanh z ^ j‖ ≤
      36 * localCouplingSlope A s u d + 18 * Real.exp (-z.re) * localCouplingIntercept A s B u d := by
  have hSlope : 0 ≤ localCouplingSlope A s u d := by unfold localCouplingSlope; positivity
  have hIntercept : 0 ≤ localCouplingIntercept A s B u d := by
    unfold localCouplingIntercept partialBlockThreshold
    positivity
  apply complex_sech_abel_sqrt_prefix hx hy hSlope hIntercept
  intro k hk
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    reverse_prefix_eq_coefficient_interval f (by omega : k + 1 ≤ n + 1)]
  have h := (hIntervals (n + 1 - (k + 1)) ((Nat.sub_le _ _).trans hn) (n + 1) hn (Nat.sub_le _ _)).trans
    (coefficientIntervalThreshold_affine_sqrt (s := s) (B := B) (d := d) hA hu)
  have hLen : n + 1 - (n + 1 - (k + 1)) = k + 1 := by omega
  simpa only [hLen, Nat.cast_add, Nat.cast_one] using h

end KacFiniteMomentLimitSet
