import KacFiniteMomentLimitSet.SparseBlockParameters

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem uniform_dyadic_retained_support_constant
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∃ A : ℕ, 0 < A ∧ ∀ q : ℕ → ℝ, (∀ b, 0 < q b) →
      ∀ᵐ X ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
        ((retainedSupport (dyadicSparseScale q b) p n X).card : ℝ) < (A : ℝ) * q b := by
  obtain ⟨A₀, hA₀, hTail⟩ := block_retained_support_power_tail hp zero_lt_one hM
  let A : ℕ := ⌈A₀⌉₊ + 1
  have hA : 0 < A := Nat.succ_pos _
  have hAA : A₀ ≤ (A : ℝ) := by
    have h := Nat.le_ceil A₀
    dsimp only [A]
    push_cast
    linarith only [h]
  refine ⟨A, hA, ?_⟩
  intro q hq
  let E (b : ℕ) : Set (ℕ → ℝ) := {X | ∃ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
    A₀ * q b ≤ ((retainedSupport (dyadicSparseScale q b) p n X).card : ℝ)}
  have hBound (b : ℕ) : (iidCoefficientMeasure ν).real (E b) ≤
      Real.exp (sparseMomentConstant ν p) * (1 / 2 : ℝ) ^ b := by
    have h := hTail (2 ^ b) (dyadicSparseScale q b) (q b) (by positivity)
      (dyadicSparseScale_pos q b) (sparseBlockScale_log_budget _ (hq b))
    have he : Real.exp (-(1 : ℝ) * Real.log ((2 ^ b : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ b := by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log (by positivity), Nat.cast_pow, ← inv_pow]
      norm_num
    simpa only [he] using h
  have hSum : Summable (fun b => (iidCoefficientMeasure ν).real (E b)) :=
    ((summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
      (Real.exp (sparseMomentConstant ν p))).of_nonneg_of_le (fun _ => measureReal_nonneg) hBound
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hSum] with X hX
  filter_upwards [hX] with b hb
  intro n hn
  have hSmall : ((retainedSupport (dyadicSparseScale q b) p n X).card : ℝ) < A₀ * q b :=
    lt_of_not_ge (fun h => hb ⟨n, hn, h⟩)
  exact hSmall.trans_le (mul_le_mul_of_nonneg_right hAA (hq b).le)

end KacFiniteMomentLimitSet
