import Mathlib

set_option autoImplicit false

/-! Complex Abel summation with square-root local prefix errors. The bound
preserves the variance saving of independent finite coupling blocks. -/

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem complex_finite_abel (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (∑ j ∈ range (n + 1), a j * z ^ j) =
      (1 - z) * (∑ k ∈ range n, (∑ j ∈ range (k + 1), a j) * z ^ k) +
        (∑ j ∈ range (n + 1), a j) * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (f := fun j => a j * z ^ j), ih,
      sum_range_succ (f := fun k => (∑ j ∈ range (k + 1), a j) * z ^ k),
      sum_range_succ (f := a) (n := n + 1), pow_succ]
    ring

theorem finite_geometric_mass (r : ℝ) (n : ℕ) :
    (1 - r) * (∑ j ∈ range n, r ^ j) = 1 - r ^ n := by
  rw [← neg_sub r 1, neg_mul, mul_comm (r - 1), geom_sum_mul, neg_sub]

theorem finite_geometric_first_moment (r : ℝ) (n : ℕ) :
    (1 - r) * (∑ j ∈ range n, ((j : ℝ) + 1) * r ^ j) =
      (∑ j ∈ range n, r ^ j) - (n : ℝ) * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]
    ring

theorem finite_geometric_moment_bounds {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (n : ℕ) :
    (1 - r) * (∑ j ∈ range n, r ^ j) ≤ 1 ∧
      (1 - r) ^ 2 * (∑ j ∈ range n, ((j : ℝ) + 1) * r ^ j) ≤ 1 := by
  have hG : (1 - r) * (∑ j ∈ range n, r ^ j) ≤ 1 := by
    rw [finite_geometric_mass]
    exact sub_le_self _ (pow_nonneg hr _)
  refine ⟨hG, ?_⟩
  calc
    _ = (1 - r) * ((1 - r) * (∑ j ∈ range n, ((j : ℝ) + 1) * r ^ j)) := by ring
    _ ≤ (1 - r) * (∑ j ∈ range n, r ^ j) := by
      rw [finite_geometric_first_moment]
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr _))) (sub_nonneg.mpr hr₁)
    _ ≤ 1 := hG

theorem finite_geometric_sqrt_moment {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    (1 - r) * (∑ j ∈ range n, Real.sqrt ((j : ℝ) + 1) * r ^ j) ≤
      1 / Real.sqrt (1 - r) := by
  let S := ∑ j ∈ range n, Real.sqrt ((j : ℝ) + 1) * r ^ j
  let F := ∑ j ∈ range n, ((j : ℝ) + 1) * r ^ j
  let G := ∑ j ∈ range n, r ^ j
  have hGap : 0 < 1 - r := sub_pos.mpr hr₁
  have hRoot : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr hGap
  have hCS : S ^ 2 ≤ F * G := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (range n)
      (fun j _ => mul_nonneg (by positivity) (pow_nonneg hr _))
      (fun j _ => pow_nonneg hr _)
    intro j _
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    ring
  have hBounds := finite_geometric_moment_bounds hr hr₁.le n
  have hSq : ((1 - r) * S * Real.sqrt (1 - r)) ^ 2 ≤ 1 := by
    calc
      _ = (1 - r) ^ 3 * S ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hGap.le]; ring
      _ ≤ (1 - r) ^ 3 * (F * G) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = ((1 - r) ^ 2 * F) * ((1 - r) * G) := by ring
      _ ≤ 1 * 1 := mul_le_mul hBounds.2 hBounds.1 (by dsimp only [G]; positivity) zero_le_one
      _ = 1 := one_mul _
  have hLin : (1 - r) * S * Real.sqrt (1 - r) ≤ 1 := by nlinarith
  exact (le_div_iff₀ hRoot).mpr hLin

theorem geometric_sqrt_terminal_bound {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) * r ^ n ≤ 1 / Real.sqrt (1 - r) := by
  have hGap : 0 < 1 - r := sub_pos.mpr hr₁
  have hRoot : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr hGap
  have hTerm : ((n : ℝ) + 1) * r ^ n ≤ ∑ j ∈ range (n + 1), r ^ j := by
    calc
      _ = ∑ _ ∈ range (n + 1), r ^ n := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun j hj => pow_le_pow_of_le_one hr hr₁.le (by
        have := mem_range.mp hj
        omega))
  have hMoment : (1 - r) * (((n : ℝ) + 1) * r ^ n) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hTerm hGap.le).trans (finite_geometric_moment_bounds hr hr₁.le (n + 1)).1
  have hSq : (Real.sqrt ((n : ℝ) + 1) * r ^ n * Real.sqrt (1 - r)) ^ 2 ≤ 1 := by
    calc
      _ = ((1 - r) * (((n : ℝ) + 1) * r ^ n)) * r ^ n := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hGap.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        ring
      _ ≤ 1 * 1 := mul_le_mul hMoment (pow_le_one₀ hr hr₁.le) (pow_nonneg hr _) zero_le_one
      _ = 1 := one_mul _
  have hLin : Real.sqrt ((n : ℝ) + 1) * r ^ n * Real.sqrt (1 - r) ≤ 1 := by nlinarith
  exact (le_div_iff₀ hRoot).mpr hLin

theorem complex_abel_sqrt_prefix_bound {a : ℕ → ℂ} {n : ℕ} {z : ℂ} {S E C : ℝ}
    (hz : ‖z‖ < 1) (hS : 0 ≤ S) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hSector : ‖1 - z‖ ≤ C * (1 - ‖z‖))
    (hPrefix : ∀ k ≤ n, ‖∑ j ∈ range (k + 1), a j‖ ≤ S * Real.sqrt ((k : ℝ) + 1) + E) :
    ‖∑ j ∈ range (n + 1), a j * z ^ j‖ ≤
      (C + 1) * (S / Real.sqrt (1 - ‖z‖) + E) := by
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hr₁ : r < 1 := hz
  have hGap : 0 ≤ 1 - r := sub_nonneg.mpr hr₁.le
  have hSum : ‖∑ k ∈ range n, (∑ j ∈ range (k + 1), a j) * z ^ k‖ ≤
      S * (∑ k ∈ range n, Real.sqrt ((k : ℝ) + 1) * r ^ k) + E * (∑ k ∈ range n, r ^ k) := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    rw [norm_mul, norm_pow]
    have h := mul_le_mul_of_nonneg_right (hPrefix k (by have := mem_range.mp hk; omega)) (pow_nonneg hr k)
    dsimp only [r] at h ⊢
    nlinarith only [h]
  have hWeighted : (1 - r) * (S * (∑ k ∈ range n, Real.sqrt ((k : ℝ) + 1) * r ^ k) +
      E * (∑ k ∈ range n, r ^ k)) ≤ S / Real.sqrt (1 - r) + E := by
    have h₁ := mul_le_mul_of_nonneg_left (finite_geometric_sqrt_moment hr hr₁ n) hS
    have h₂ := mul_le_mul_of_nonneg_left (finite_geometric_moment_bounds hr hr₁.le n).1 hE
    convert add_le_add h₁ h₂ using 1 <;> ring
  have hTerminal : (S * Real.sqrt ((n : ℝ) + 1) + E) * r ^ n ≤
      S / Real.sqrt (1 - r) + E := by
    have h₁ := mul_le_mul_of_nonneg_left (geometric_sqrt_terminal_bound hr hr₁ n) hS
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr₁.le (n := n)) hE
    convert add_le_add h₁ h₂ using 1 <;> ring
  rw [complex_finite_abel]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ (C * (1 - r)) * (S * (∑ k ∈ range n, Real.sqrt ((k : ℝ) + 1) * r ^ k) +
        E * (∑ k ∈ range n, r ^ k)) + (S * Real.sqrt ((n : ℝ) + 1) + E) * r ^ n :=
      add_le_add (mul_le_mul hSector hSum (norm_nonneg _) (mul_nonneg hC hGap))
        (mul_le_mul_of_nonneg_right (hPrefix n le_rfl) (pow_nonneg hr n))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hWeighted hC
      nlinarith only [h, hTerminal]

end KacFiniteMomentLimitSet
