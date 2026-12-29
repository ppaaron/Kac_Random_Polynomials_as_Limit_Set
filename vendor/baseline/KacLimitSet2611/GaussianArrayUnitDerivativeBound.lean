import KacLimitSet2611.GaussianArrayShortCellCount
import KacLimitSet2611.GaussianUnitDerivativeTail

/-! A common logarithmic derivative bound applies to every unit interval
used by a deterministic finite partition, simultaneously in all large rows. -/

open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem exists_ae_gaussian_row_unit_derivative_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℕ → Ω → ℕ → ℝ) (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    (M : ℕ → ℕ) (a : (n : ℕ) → Fin (M n) → ℝ)
    (hM : ∀ᶠ n : ℕ in atTop, M n ≤ n+1) :
    ∃ B > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n),
      let f := fun u => gaussianRegularProcess u (g n ω)
      ∀ t ∈ Icc (a n j) (a n j+1),
        |deriv f t| ≤ B*Real.log ((n:ℝ)+1) ∧
        |deriv (deriv f) t| ≤ B*Real.log ((n:ℝ)+1) := by
  obtain ⟨C,hC,B,hB,hbd⟩ := exists_gaussianUnitDerivativeBad_measureReal_le
  refine ⟨B*3,mul_pos hB (by norm_num),?_⟩
  let F (n : ℕ) (j : Fin (M n)) :=
    gaussianUnitDerivativeBad (a n j) (B*3*Real.log ((n:ℝ)+1))
  have htail : ∀ᶠ n : ℕ in atTop, ∀ j, gaussianCoefficientMeasure.real (F n j) ≤
      C*((((n:ℝ)+1)^3)⁻¹) := by
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
      eventually_ge_atTop (1:ℕ)] with n hn hnat j
    let N := (n:ℝ)+1
    have hN : 0 < N := by unfold N; positivity
    have hl : 1 ≤ Real.log N :=
      hn.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by unfold N; linarith))
    have ha : 1 ≤ 3*Real.log N := by linarith only [hl]
    change gaussianCoefficientMeasure.real (gaussianUnitDerivativeBad (a n j) (B*3*Real.log N)) ≤
      C*(N^3)⁻¹
    rw [mul_assoc]
    refine (hbd _ ha (a n j)).trans_eq ?_
    rw [Real.exp_neg,show (3:ℝ)=(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hN]
  filter_upwards [ae_gaussian_rows_avoid_small_cells g hg M hM F
    (fun n j => measurableSet_gaussianUnitDerivativeBad _ _) hC htail] with ω hω
  filter_upwards [hω] with n hn j
  dsimp only
  intro t ht
  exact ⟨le_of_not_gt (fun h => hn j ⟨t,ht,Or.inl h⟩),
    le_of_not_gt (fun h => hn j ⟨t,ht,Or.inr h⟩)⟩

end KacLimitSet2611
