import KacFiniteMomentLimitSet.GaussianCellGrid
import KacFiniteMomentLimitSet.ComplexGridBudget
import KacLimitSet2611.GaussianUnitDerivativeTail

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

def gaussianCellTestBad (x : ℕ → ℝ) (m : ℕ) (δ : ℝ) (j : ℕ) : Set (ℕ → ℝ) :=
  gaussianEndpointCellBad (x j) (x (j + 1)) δ ∪ gaussianGridJetCellBad (x j) m δ

theorem gaussian_partition_uniform_transversality {κ ε c₀ G : ℝ}
    (hκ : 3 / 4 < κ) (hε : 0 < ε) (hc₀ : 0 < c₀) (hG : 0 < G) (D : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ x : ℕ → ℝ, (∀ j : ℕ, 1 / 16 ≤ x (j + 1) - x j ∧ x (j + 1) - x j ≤ 1) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 2 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, let δ := Real.exp (-c₀ * T ^ κ); let m := gaussianCellJetGridSize B T δ
          finiteCandidateCellCount (fun i : Fin N => gaussianCellTestBad x m δ i.val) sample ≤ 64 * smallJetCellThreshold ε T ∧
            ∀ i : Fin N, sample ∉ gaussianCellTestBad x m δ i.val →
              δ < |gaussianRegularProcess (x i.val) sample| ∧ δ < |gaussianRegularProcess (x (i.val + 1)) sample| ∧
              ∀ t ∈ Icc (x i.val) (x (i.val + 1)), |gaussianRegularProcess t sample| ≤ δ →
                δ ≤ |deriv (fun u => gaussianRegularProcess u sample) t| := by
  classical
  obtain ⟨C₀, hC₀, B₀, hB₀, hUnit⟩ := exists_gaussianUnitDerivativeBad_measureReal_le
  let A₀ : ℝ := |D| + 3
  have hA₀ : 1 ≤ A₀ := by dsimp only [A₀]; linarith only [abs_nonneg D]
  let B : ℝ := B₀ * A₀
  have hB : 0 < B := mul_pos hB₀ (zero_lt_one.trans_le hA₀)
  have hPrefactor := eventually_stretched_exp_linear_lower (κ := 1) (L := 1)
    (by norm_num) (by norm_num) (2 * G * C₀)
  simp only [Real.rpow_one, one_mul] at hPrefactor
  refine ⟨B, hB, ?_⟩
  filter_upwards [gaussian_partition_bad_cell_exponential_tail hκ hε hc₀ hG hB D,
    hPrefactor, eventually_ge_atTop (1 : ℝ)] with T hJetTail hPrefactor hT
  intro N hN x hx
  let δ : ℝ := Real.exp (-c₀ * T ^ κ)
  let m : ℕ := gaussianCellJetGridSize B T δ
  let Eder : Set (ℕ → ℝ) := ⋃ i : Fin N, gaussianUnitDerivativeBad (x i.val) (B * T)
  let Ejet : Set (ℕ → ℝ) := gaussianPartitionBadCellExcess N x m (smallJetCellThreshold ε T) δ
  have hOne (i : Fin N) : gaussianCoefficientMeasure.real (gaussianUnitDerivativeBad (x i.val) (B * T)) ≤
      C₀ * Real.exp (-A₀ * T) := by
    have hArg : 1 ≤ A₀ * T := one_le_mul_of_one_le_of_one_le hA₀ hT
    have h := hUnit (A₀ * T) hArg (x i.val)
    rw [← show B * T = B₀ * (A₀ * T) by dsimp only [B]; ring] at h
    simpa only [neg_mul] using h
  have hNC : (N : ℝ) * C₀ ≤ Real.exp T := by
    have hScale := mul_le_mul_of_nonneg_left (by linarith only [hT] : 1 + T ≤ 2 * T) hG.le
    have h := mul_le_mul_of_nonneg_right (hN.trans hScale) hC₀
    exact h.trans (by nlinarith only [hPrefactor])
  have hDerProb : gaussianCoefficientMeasure.real Eder ≤ Real.exp (-D * T) := by
    calc
      _ ≤ ∑ i : Fin N, gaussianCoefficientMeasure.real (gaussianUnitDerivativeBad (x i.val) (B * T)) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, C₀ * Real.exp (-A₀ * T) := sum_le_sum (fun i _ => hOne i)
      _ = ((N : ℝ) * C₀) * Real.exp (-A₀ * T) := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ Real.exp T * Real.exp (-A₀ * T) := mul_le_mul_of_nonneg_right hNC (Real.exp_pos _).le
      _ = Real.exp (T - A₀ * T) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        dsimp only [A₀]
        nlinarith only [hT, mul_le_mul_of_nonneg_right (le_abs_self D) (zero_le_one.trans hT)])
  have hJetProb : gaussianCoefficientMeasure.real Ejet ≤ Real.exp (-D * T) := hJetTail N hN x hx
  refine ⟨Eder ∪ Ejet, ?_, ?_, ?_⟩
  · exact (MeasurableSet.iUnion (fun i : Fin N => measurableSet_gaussianUnitDerivativeBad _ _)).union
      (measurableSet_gaussianPartitionBadCellExcess _ _ _ _ _)
  · exact (measureReal_union_le Eder Ejet).trans ((add_le_add hDerProb hJetProb).trans_eq (by ring))
  · intro sample hGood
    have hNotJet : sample ∉ Ejet := fun h => hGood (Or.inr h)
    refine ⟨gaussianPartitionBadCellCount_le_of_notMem_excess hNotJet, ?_⟩
    intro i hGoodCell
    have hNoEndpoint : sample ∉ gaussianEndpointCellBad (x i.val) (x (i.val + 1)) δ :=
      fun h => hGoodCell (Or.inl h)
    have hNoJet : sample ∉ gaussianGridJetCellBad (x i.val) m δ := fun h => hGoodCell (Or.inr h)
    have hLeft : δ < |gaussianRegularProcess (x i.val) sample| := by
      apply lt_of_not_ge
      intro h
      exact hNoEndpoint ⟨⟨0, by decide⟩, by simpa only [endpointCandidateSite, Fin.val_zero, ite_true] using h⟩
    have hRight : δ < |gaussianRegularProcess (x (i.val + 1)) sample| := by
      apply lt_of_not_ge
      intro h
      exact hNoEndpoint ⟨⟨1, by decide⟩, by simpa only [endpointCandidateSite, if_neg (by norm_num : ¬(1 : ℕ) = 0)] using h⟩
    refine ⟨hLeft, hRight, ?_⟩
    intro t ht hVal
    apply le_of_not_gt
    intro hDer
    have hNoDer : sample ∉ gaussianUnitDerivativeBad (x i.val) (B * T) :=
      fun h => hGood (Or.inl (mem_iUnion.mpr ⟨i, h⟩))
    have hBound : ∀ v ∈ Icc (x i.val) (x i.val + 1),
        |deriv (fun u => gaussianRegularProcess u sample) v| ≤ B * T ∧
          |deriv (deriv (fun u => gaussianRegularProcess u sample)) v| ≤ B * T := by
      intro v hv
      exact ⟨le_of_not_gt (fun h => hNoDer ⟨v, hv, Or.inl h⟩), le_of_not_gt (fun h => hNoDer ⟨v, hv, Or.inr h⟩)⟩
    have hContDiff : ContDiff ℝ 2 (fun u => gaussianRegularProcess u sample) := by
      apply contDiff_iff_contDiffAt.mpr
      intro v
      exact (gaussianRegularProcess_analytic sample v (mem_univ v)).contDiffAt
    have htUnit : t ∈ Icc (x i.val) (x i.val + 1) := ⟨ht.1, ht.2.trans (by linarith only [(hx i.val).2])⟩
    obtain ⟨j, hj₀, hj₁⟩ := exists_unitGridPoint_small_jet hContDiff htUnit
      (mul_nonneg hB.le (zero_le_one.trans hT)) (gaussianCellJetGrid_mesh B T (Real.exp_pos _)) hBound hVal hDer.le
    exact hNoJet ⟨j, hj₀, hj₁⟩

end KacFiniteMomentLimitSet
