import KacFiniteMomentLimitSet.JointRootTail

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem weighted_half_geometric_sum (N : ℕ) :
    (∑ j ∈ range N, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) =
      4 - 2 * ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [sum_range_succ, ih, pow_succ]; push_cast; ring

theorem half_geometric_log_budget {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    (∑ j ∈ range N, (1 / 2 : ℝ) ^ j * (A + ((j : ℝ) + 1) * B)) ≤ 2 * A + 4 * B := by
  have hOne : (∑ j ∈ range N, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    rw [half_geometric_partial_sum]
    exact sub_le_self _ (by positivity)
  have hTwo : (∑ j ∈ range N, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) ≤ 4 := by
    rw [weighted_half_geometric_sum]
    exact sub_le_self _ (by positivity)
  have hEq : (∑ j ∈ range N, (1 / 2 : ℝ) ^ j * (A + ((j : ℝ) + 1) * B)) =
      A * (∑ j ∈ range N, (1 / 2 : ℝ) ^ j) + B * (∑ j ∈ range N, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [hEq]
  have h₁ := mul_le_mul_of_nonneg_left hOne hA
  have h₂ := mul_le_mul_of_nonneg_left hTwo hB
  linarith only [h₁, h₂]

set_option maxHeartbeats 1000000 in
theorem log_sum_le_of_dyadic_threshold_card
    {ι : Type*} [Fintype ι] (h : ι → ℝ) {H A : ℝ} (hH : 2 ≤ H) (hA : 0 ≤ A)
    (hMin : ∀ i, H ≤ h i)
    (hCard : ∀ v : ℝ, H ≤ v →
      (((Finset.univ : Finset ι).filter (fun i => v ≤ h i ∧ h i < 2 * v)).card : ℝ) ≤ A / v) :
    (∑ i, Real.log (Real.exp 1 + h i)) ≤
      (A / H) * (2 * Real.log (Real.exp 1 + H) + 4 * Real.log 2) := by
  classical
  have hHPos : 0 < H := by linarith only [hH]
  have hRatio (i : ι) : 1 ≤ h i / H := (one_le_div hHPos).mpr (hMin i)
  choose j hj using (fun i => exists_nat_pow_near (hRatio i) (by norm_num : (1 : ℝ) < 2))
  let N := (Finset.univ : Finset ι).sup j + 1
  have hjN (i : ι) (_hi : i ∈ (Finset.univ : Finset ι)) : j i ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ i)))
  have hBounds (i : ι) : H * (2 : ℝ) ^ j i ≤ h i ∧ h i < H * (2 : ℝ) ^ (j i + 1) := by
    constructor
    · have hh := (le_div_iff₀ hHPos).mp (hj i).1
      linarith only [hh]
    · have hh := (div_lt_iff₀ hHPos).mp (hj i).2
      linarith only [hh]
  have hExp : 0 < Real.exp 1 := Real.exp_pos 1
  have hLog : 0 ≤ Real.log (Real.exp 1 + H) := Real.log_nonneg (by linarith only [hExp, hH])
  have hLogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hEach (r : ℕ) :
      (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => j i = r), Real.log (Real.exp 1 + h i)) ≤
        (A / H) * (1 / 2 : ℝ) ^ r * (Real.log (Real.exp 1 + H) + ((r : ℝ) + 1) * Real.log 2) := by
    let S := (Finset.univ : Finset ι).filter (fun i => j i = r)
    let v := H * (2 : ℝ) ^ r
    let B := Real.log (Real.exp 1 + H) + ((r : ℝ) + 1) * Real.log 2
    have hv : H ≤ v := by
      have hPow : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      exact (mul_one H).symm ▸ mul_le_mul_of_nonneg_left hPow hHPos.le
    have hSub : S ⊆ (Finset.univ : Finset ι).filter (fun i => v ≤ h i ∧ h i < 2 * v) := by
      intro i hi
      have hij := (mem_filter.mp hi).2
      have hiBounds := hBounds i
      rw [hij] at hiBounds
      refine mem_filter.mpr ⟨Finset.mem_univ _, hiBounds.1, ?_⟩
      simpa only [pow_succ, v, mul_assoc, mul_comm, mul_left_comm] using hiBounds.2
    have hCardS : (S.card : ℝ) ≤ A / v :=
      (Nat.cast_le.mpr (card_le_card hSub)).trans (hCard v hv)
    have hB : 0 ≤ B := add_nonneg hLog (mul_nonneg (by positivity) hLogTwo)
    have hLogBound (i : ι) (hi : i ∈ S) : Real.log (Real.exp 1 + h i) ≤ B := by
      have hij := (mem_filter.mp hi).2
      have hiBound := (hBounds i).2.le
      rw [hij] at hiBound
      have hPow : (1 : ℝ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
      have hProduct := mul_le_mul_of_nonneg_right hPow hExp.le
      have hUpper : Real.exp 1 + h i ≤ (2 : ℝ) ^ (r + 1) * (Real.exp 1 + H) := by
        nlinarith only [hiBound, hProduct]
      have hLogUpper := Real.log_le_log (by linarith only [hExp, hMin i, hH] : 0 < Real.exp 1 + h i) hUpper
      rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' (by positivity), Real.log_pow] at hLogUpper
      push_cast at hLogUpper
      dsimp only [B]
      linarith only [hLogUpper]
    calc
      _ ≤ ∑ _i ∈ S, B := sum_le_sum hLogBound
      _ = (S.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (A / v) * B := mul_le_mul_of_nonneg_right hCardS hB
      _ = _ := by
        dsimp only [v, B]
        simp only [one_div_pow, one_pow]
        field_simp
  rw [← sum_fiberwise_of_maps_to hjN (fun i => Real.log (Real.exp 1 + h i))]
  calc
    _ ≤ ∑ r ∈ range N,
        (A / H) * (1 / 2 : ℝ) ^ r * (Real.log (Real.exp 1 + H) + ((r : ℝ) + 1) * Real.log 2) :=
      sum_le_sum (fun r _ => hEach r)
    _ = (A / H) * ∑ r ∈ range N,
        (1 / 2 : ℝ) ^ r * (Real.log (Real.exp 1 + H) + ((r : ℝ) + 1) * Real.log 2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (half_geometric_log_budget hLog hLogTwo N) (div_nonneg hA hHPos.le)

end KacFiniteMomentLimitSet
