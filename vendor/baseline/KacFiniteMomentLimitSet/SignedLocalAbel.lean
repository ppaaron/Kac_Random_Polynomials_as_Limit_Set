import KacFiniteMomentLimitSet.NormalizedComplexAbel
import KacLimitSet2611.KacIntervalParity

set_option autoImplicit false

/-! Two ordinary parity couplings control both signs on every reversed
row, with one pair of good events and a fixed factor in the complex bound. -/

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem interleave_zero : interleaveKacCoefficients (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext i
  unfold interleaveKacCoefficients
  cases Equiv.natSumNatEquivNat.symm i <;> rfl

theorem interleave_affine_error (x y g h : ℕ → ℝ) (μ σ : ℝ) :
    interleaveKacCoefficients (fun i => x i - μ - σ * g i) (fun i => y i - μ - σ * h i) =
      fun i => interleaveKacCoefficients x y i - μ - σ * interleaveKacCoefficients g h i := by
  funext i
  unfold interleaveKacCoefficients
  cases Equiv.natSumNatEquivNat.symm i <;> rfl

theorem signed_interval_interleave (f g : ℕ → ℝ) {σ : ℝ} (hσ : |σ| = 1)
    {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Ico a b, σ ^ i * interleaveKacCoefficients f g i) =
      (∑ i ∈ Ico ((a + 1) / 2) ((b + 1) / 2), f i) +
        σ * (∑ i ∈ Ico (a / 2) (b / 2), g i) := by
  simpa only [kacSignedIntervalDifference, interleave_zero, sub_zero, one_pow, one_mul] using
    kacSignedIntervalDifference_interleave f g (fun _ => 0) (fun _ => 0) hσ hab

theorem signed_interleaved_interval_bound {f g : ℕ → ℝ} {N a b : ℕ} {S E σ : ℝ}
    (hS : 0 ≤ S) (hσ : |σ| = 1) (hab : a ≤ b) (hb : b ≤ N)
    (hf : ∀ a ≤ N, ∀ b ≤ N, a ≤ b → |∑ i ∈ Ico a b, f i| ≤ S * Real.sqrt ((b - a : ℕ) : ℝ) + E)
    (hg : ∀ a ≤ N, ∀ b ≤ N, a ≤ b → |∑ i ∈ Ico a b, g i| ≤ S * Real.sqrt ((b - a : ℕ) : ℝ) + E) :
    |∑ i ∈ Ico a b, σ ^ i * interleaveKacCoefficients f g i| ≤
      2 * S * Real.sqrt ((b - a : ℕ) : ℝ) + 2 * E := by
  have hEven := hf ((a + 1) / 2) (by omega) ((b + 1) / 2) (by omega) (by omega)
  have hOdd := hg (a / 2) (by omega) (b / 2) (by omega) (by omega)
  have hLenEven : (b + 1) / 2 - (a + 1) / 2 ≤ b - a := by omega
  have hLenOdd : b / 2 - a / 2 ≤ b - a := by omega
  have hRootEven := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hLenEven :
    (((b + 1) / 2 - (a + 1) / 2 : ℕ) : ℝ) ≤ (b - a : ℕ))) hS
  have hRootOdd := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hLenOdd :
    ((b / 2 - a / 2 : ℕ) : ℝ) ≤ (b - a : ℕ))) hS
  rw [signed_interval_interleave f g hσ hab]
  apply (abs_add_le _ _).trans
  rw [abs_mul, hσ, one_mul]
  nlinarith only [hEven, hOdd, hRootEven, hRootOdd]

theorem signed_reversed_interleave_complex_bound {f g : ℕ → ℝ} {N n : ℕ} {S E σ : ℝ}
    (hS : 0 ≤ S) (hE : 0 ≤ E) (hσ : |σ| = 1) (hn : n + 1 ≤ N)
    (hf : ∀ a ≤ N, ∀ b ≤ N, a ≤ b → |∑ i ∈ Ico a b, f i| ≤ S * Real.sqrt ((b - a : ℕ) : ℝ) + E)
    (hg : ∀ a ≤ N, ∀ b ≤ N, a ≤ b → |∑ i ∈ Ico a b, g i| ≤ S * Real.sqrt ((b - a : ℕ) : ℝ) + E)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖(Complex.cosh z)⁻¹ * ∑ j ∈ range (n + 1),
      (((σ ^ j * interleaveKacCoefficients f g (n - j) : ℝ)) : ℂ) * Complex.tanh z ^ j‖ ≤
      72 * S + 36 * Real.exp (-z.re) * E := by
  have hPrefix (k : ℕ) (hk : k ≤ n) :
      ‖∑ j ∈ range (k + 1), (((σ ^ j * interleaveKacCoefficients f g (n - j) : ℝ)) : ℂ)‖ ≤
        (2 * S) * Real.sqrt ((k : ℝ) + 1) + 2 * E := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    have hRev := abs_kacSignedPrefixDifference_reverse_eq_interval
      (interleaveKacCoefficients f g) (fun _ => 0) hσ (by omega : k + 1 ≤ n + 1)
    simp only [kacSignedPrefixDifference, kacSignedIntervalDifference, reverseKacCoefficients, sub_zero] at hRev
    rw [hRev]
    have hBound := signed_interleaved_interval_bound hS hσ (Nat.sub_le (n + 1) (k + 1)) hn hf hg
    have hLen : n + 1 - (n + 1 - (k + 1)) = k + 1 := by omega
    simpa only [hLen, Nat.cast_add, Nat.cast_one] using hBound
  have h := complex_sech_abel_sqrt_prefix hx hy (mul_nonneg (by norm_num) hS)
    (mul_nonneg (by norm_num) hE) hPrefix
  convert h using 1 <;> ring

end KacFiniteMomentLimitSet
