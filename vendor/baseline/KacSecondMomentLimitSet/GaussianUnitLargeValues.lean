import KacSecondMomentLimitSet.HigherGaussianPathFrames
import KacSecondMomentLimitSet.CongruentCellCountTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

theorem gaussian_joint_separated_large_values {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (m : ℕ) (u : Fin m → ℝ),
      (∀ i, 0 < u i) → (∀ i j, 32 * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|) →
      gaussianCoefficientMeasure.real {sample | ∀ i, M ≤ |gaussianRegularProcess (u i) sample|} ≤
        2 * Real.exp (-Λ * m) := by
  obtain ⟨C, hC, hFrame⟩ := gaussian_higher_path_frame_exponential_bound 0
  let K := Real.log 2 + C * (1 + 2 / 32) / 2
  have hK : 0 < K := add_pos (Real.log_pos (by norm_num)) (by positivity)
  let M := 1 + K + Λ
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hK, hΛ]
  refine ⟨M, hM, ?_⟩
  intro m u hu hSep
  let X (sample : ℕ → ℝ) := ∑ i, |gaussianRegularProcess (u i) sample|
  have hMoment := hFrame m (fun _ => 0) (fun _ => le_rfl) u 32 (by norm_num) hu hSep
  simp only [iteratedDeriv_zero] at hMoment
  have hInt : Integrable (fun sample => Real.exp (1 * X sample)) gaussianCoefficientMeasure := by
    simpa only [one_mul] using hMoment.1
  have hPower : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hMGF : mgf X gaussianCoefficientMeasure 1 ≤ 2 * Real.exp (K * m) := by
    change (∫ sample, Real.exp (1 * X sample) ∂gaussianCoefficientMeasure) ≤ _
    simp only [one_mul]
    refine hMoment.2.trans_eq ?_
    rw [hPower, mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [K]
    ring
  have hSubset : {sample | ∀ i, M ≤ |gaussianRegularProcess (u i) sample|} ⊆ {sample | M * m ≤ X sample} := by
    intro sample hSample
    have hh := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hSample i)
    change M * (m : ℝ) ≤ ∑ i, |gaussianRegularProcess (u i) sample|
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hh
  have hTail := measure_ge_le_exp_mul_mgf (X := X) (M * m) (by norm_num : (0 : ℝ) ≤ 1) hInt
  calc
    _ ≤ gaussianCoefficientMeasure.real {sample | M * m ≤ X sample} := measureReal_mono hSubset
    _ ≤ Real.exp (-(M * m)) * mgf X gaussianCoefficientMeasure 1 := by simpa only [neg_one_mul] using hTail
    _ ≤ Real.exp (-(M * m)) * (2 * Real.exp (K * m)) := mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le
    _ = 2 * Real.exp (-M * m + K * m) := by
      rw [show Real.exp (-(M * (m : ℝ))) * (2 * Real.exp (K * m)) =
        2 * (Real.exp (-(M * (m : ℝ))) * Real.exp (K * m)) by ring, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      dsimp only [M]
      nlinarith only [Nat.cast_nonneg (α := ℝ) m])) (by norm_num)

theorem gaussian_unit_large_value_count_tail {A D ζ Λ : ℝ} (hΛ : 0 < Λ)
    (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (N : ℕ) (a T : ℝ), 0 < a → 0 ≤ T → (N : ℝ) ≤ A * T →
      gaussianCoefficientMeasure.real {sample | ζ * T ≤
        (((univ : Finset (Fin N)).filter (fun i => M ≤ |gaussianRegularProcess (a + (i.val : ℝ)) sample|)).card : ℝ)} ≤
          128 * Real.exp (-(D * T)) := by
  obtain ⟨M, hM, hJoint⟩ := gaussian_joint_separated_large_values hΛ
  refine ⟨M, hM, ?_⟩
  intro N a T ha hT hN
  have hh := congruent_cell_bad_count_exponential_bound N
    (fun i => {sample | M ≤ |gaussianRegularProcess (a + (i.val : ℝ)) sample|})
    (by norm_num : (0 : ℝ) ≤ 2) hΛ.le hT hN hRate (by
      intro m v hv hMod
      have hvNat : StrictMono (fun i => (v i).val) := fun i j hij => hv hij
      have hWithin (i : Fin m) (_b : Fin 1) : a + ((v i).val : ℝ) ∈
          Icc (a + ((v i).val : ℝ)) (a + ((v i).val : ℝ) + 1) := ⟨le_rfl, by linarith⟩
      have hSep := congruent_unit_cells_separated (fun i => (v i).val) hvNat hMod a
        (fun i (_b : Fin 1) => a + ((v i).val : ℝ)) hWithin
      exact hJoint m (fun i => a + ((v i).val : ℝ)) (fun i => add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
        (fun i j => hSep i j 0 0))
  simpa only [Set.mem_setOf_eq, show (64 : ℝ) * 2 = 128 by norm_num] using hh

end KacSecondMomentLimitSet
