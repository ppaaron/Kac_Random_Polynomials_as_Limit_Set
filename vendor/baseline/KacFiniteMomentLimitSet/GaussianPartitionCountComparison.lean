import KacFiniteMomentLimitSet.GaussianPartitionTransversality
import KacFiniteMomentLimitSet.LocalPartitionPerturbationCount

set_option autoImplicit false

open Filter MeasureTheory KacLimitSet2611 Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_partition_count_comparison {κ ε c₀ G : ℝ}
    (hκ : 3 / 4 < κ) (hε : 0 < ε) (hc₀ : 0 < c₀) (hG : 0 < G) (D : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ x : ℕ → ℝ, (∀ j : ℕ, 1 / 16 ≤ x (j + 1) - x j ∧ x (j + 1) - x j ≤ 1) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 2 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ g : ℝ → ℝ, ContinuousOn g (Icc (x 0) (x N)) →
          {t | t ∈ Icc (x 0) (x N) ∧ g t = 0}.Finite →
          (∀ t ∈ Icc (x 0) (x N),
            |gaussianRegularProcess t sample - g t| < Real.exp (-c₀ * T ^ κ) ∧
            |deriv (fun u => gaussianRegularProcess u sample) t - deriv g t| < Real.exp (-c₀ * T ^ κ)) →
          ∀ q : ℕ, (∀ j < N,
            {t | t ∈ Icc (x j) (x (j + 1)) ∧ gaussianRegularProcess t sample = 0}.ncard ≤ q ∧
            {t | t ∈ Icc (x j) (x (j + 1)) ∧ g t = 0}.ncard ≤ q) →
          |({t | t ∈ Icc (x 0) (x N) ∧ gaussianRegularProcess t sample = 0}.ncard : ℝ) -
            ({t | t ∈ Icc (x 0) (x N) ∧ g t = 0}.ncard : ℝ)| ≤
              1 + 2 * (q : ℝ) * ((64 * smallJetCellThreshold ε T : ℕ) : ℝ) := by
  classical
  obtain ⟨B, hB, hTail⟩ := gaussian_partition_uniform_transversality hκ hε hc₀ hG D
  refine ⟨B, hB, ?_⟩
  filter_upwards [hTail] with T hTail
  intro N hN x hx
  obtain ⟨E, hMeas, hProb, hEvent⟩ := hTail N hN x hx
  refine ⟨E, hMeas, hProb, ?_⟩
  intro sample hSample g hg hGFinite hClose q hCap
  let δ : ℝ := Real.exp (-c₀ * T ^ κ)
  let m : ℕ := gaussianCellJetGridSize B T δ
  let S : Finset (Fin N) := univ.filter (fun i => sample ∈ gaussianCellTestBad x m δ i.val)
  let bad : Finset ℕ := S.map Fin.valEmbedding
  have hBadCard : bad.card ≤ 64 * smallJetCellThreshold ε T := by
    have hCard : bad.card = finiteCandidateCellCount (fun i : Fin N => gaussianCellTestBad x m δ i.val) sample := by
      rw [Finset.card_map]
      rfl
    rw [hCard]
    exact (hEvent sample hSample).1
  have hMonotone : Monotone x := monotone_nat_of_le_succ (fun j => by linarith only [(hx j).1])
  have hGood (j : ℕ) (hj : j < N) (hjBad : j ∉ bad) :
      δ < |gaussianRegularProcess (x j) sample| ∧ δ < |gaussianRegularProcess (x (j + 1)) sample| ∧
        ∀ t ∈ Icc (x j) (x (j + 1)), |gaussianRegularProcess t sample| ≤ δ →
          δ ≤ |deriv (fun u => gaussianRegularProcess u sample) t| := by
    have hNoBad : sample ∉ gaussianCellTestBad x m δ j := by
      intro h
      apply hjBad
      exact mem_map.mpr ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    exact (hEvent sample hSample).2 ⟨j, hj⟩ hNoBad
  have hF := gaussianRegularProcess_compact_zeros_finite sample (Icc (x 0) (x N)) isCompact_Icc
  have h := local_abs_ncard_partition_le_of_cellwise_perturbation hMonotone N q bad
    (gaussianRegularProcess_continuous sample).continuousOn hg (Real.exp_pos _) hF hGFinite hClose hGood hCap
  exact h.trans (by
    have hCard : (bad.card : ℝ) ≤ ((64 * smallJetCellThreshold ε T : ℕ) : ℝ) := by exact_mod_cast hBadCard
    have hMul := mul_le_mul_of_nonneg_left hCard (by positivity : 0 ≤ 2 * (q : ℝ))
    linarith only [hMul])

end KacFiniteMomentLimitSet
