import KacFiniteMomentLimitSet.SharedComplexApproximation

set_option autoImplicit false

/-! A square bound removes the square roots from the local coupling
tolerance, reducing all subsequent scale calculations to three powers. -/

namespace KacFiniteMomentLimitSet

theorem four_term_square_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

set_option maxHeartbeats 800000 in
theorem complexCouplingErrorBound_square_le {A s B u a : ℝ} {d : ℕ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hu : 0 ≤ u) (hd : 0 < d) :
    complexCouplingErrorBound A s B u d a ^ 2 ≤
      (10368 * A * u) * (d : ℝ) ^ (-s) +
      (10368 * A * u + 10616832 * u ^ 2 + 331776 * Real.exp 1 * u) *
        (Real.exp (-2 * a) * (d : ℝ)) +
      (663552 * u ^ 2) * (Real.exp (-2 * a) * B ^ 2) := by
  let S := localCouplingSlope A s u d
  let E := localCouplingIntercept A s B u d
  let t := Real.exp (-a)
  have hRootD : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hRoot : Real.sqrt ((d : ℝ) * (2 * Real.exp 1) * u) ^ 2 = (d : ℝ) * (2 * Real.exp 1) * u :=
    Real.sq_sqrt (by positivity)
  have hSlope : S ^ 2 = 4 * A * (d : ℝ) ^ (-s) * u := by
    dsimp only [S, localCouplingSlope]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ A * (d : ℝ) ^ (-s) * u)]
    ring
  have hExp : t ^ 2 = Real.exp (-2 * a) := by
    dsimp only [t]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hE : E = S * Real.sqrt (d : ℝ) + 64 * Real.sqrt (d : ℝ) * u +
      8 * Real.sqrt ((d : ℝ) * (2 * Real.exp 1) * u) + 16 * B * u := by
    dsimp only [E, S, localCouplingIntercept, partialBlockThreshold]
    ring
  have hESquare : E ^ 2 ≤ 4 * (S ^ 2 * d + 4096 * d * u ^ 2 +
      128 * Real.exp 1 * d * u + 256 * B ^ 2 * u ^ 2) := by
    rw [hE]
    have h := four_term_square_le (S * Real.sqrt (d : ℝ)) (64 * Real.sqrt (d : ℝ) * u)
      (8 * Real.sqrt ((d : ℝ) * (2 * Real.exp 1) * u)) (16 * B * u)
    simp only [mul_pow, hRootD, hRoot] at h
    convert h using 1 <;> ring
  have hError : complexCouplingErrorBound A s B u d a ^ 2 ≤ 2592 * S ^ 2 + 648 * t ^ 2 * E ^ 2 := by
    change (36 * S + 18 * t * E) ^ 2 ≤ _
    nlinarith only [sq_nonneg (36 * S - 18 * t * E)]
  have hOne : (d : ℝ) ^ (-s) ≤ 1 := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hd₁ (neg_nonpos.mpr hs)
  have hSaving := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (mul_nonneg (Real.exp_pos (-2 * a)).le (Nat.cast_nonneg d)) hOne)
    (show 0 ≤ 10368 * A * u by positivity)
  calc
    _ ≤ 2592 * S ^ 2 + 648 * t ^ 2 * E ^ 2 := hError
    _ ≤ 2592 * S ^ 2 + 648 * t ^ 2 * (4 * (S ^ 2 * d + 4096 * d * u ^ 2 +
        128 * Real.exp 1 * d * u + 256 * B ^ 2 * u ^ 2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hESquare (by positivity))
    _ = (10368 * A * u) * (d : ℝ) ^ (-s) +
        (10368 * A * u * (d : ℝ) ^ (-s) + 10616832 * u ^ 2 + 331776 * Real.exp 1 * u) *
          (Real.exp (-2 * a) * (d : ℝ)) +
        (663552 * u ^ 2) * (Real.exp (-2 * a) * B ^ 2) := by rw [hSlope, hExp]; ring
    _ ≤ _ := by nlinarith only [hSaving]

end KacFiniteMomentLimitSet
