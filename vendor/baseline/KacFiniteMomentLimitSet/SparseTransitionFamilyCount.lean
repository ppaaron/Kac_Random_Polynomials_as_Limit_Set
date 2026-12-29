import KacFiniteMomentLimitSet.SparseFilteredRootCount
import KacFiniteMomentLimitSet.SelectedFineCells
import KacFiniteMomentLimitSet.MeasurableAeException
import KacFiniteMomentLimitSet.FilteredCellSubfamilyUniform
import KacFiniteMomentLimitSet.AnalyticTubeRealC1

set_option autoImplicit false

open MeasureTheory Set Filter Polynomial Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem sparse_transition_family_uniform_count (k : ℕ) {κ c₀ ρ ε : ℝ}
    (hκ : 1 / 2 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hε : 0 < ε) (D : ℝ) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ M : ℕ, 0 < M → ∀ C G : ℝ, 0 < C → 0 < G →
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ n : Fin k → ℕ, ∀ a : ℝ, 2 ≤ a →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 2 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ c : Fin k → ℝ, ∀ F H : ℂ → ℂ,
          (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
          (∀ u : ℝ, 0 < u → (F (u : ℂ)).im = 0) →
          AnalyticOnNhd ℂ H (closedRealTube a (a + (l * (M : ℝ)) * (N : ℝ)) ρ) →
          (∀ z ∈ closedRealTube a (a + (l * (M : ℝ)) * (N : ℝ)) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc a (a + (l * (M : ℝ)) * (N : ℝ)), F =ᶠ[𝓝 (u : ℂ)]
            (fun z => gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z)) →
          ∀ B : Finset (Fin N), (B.card : ℝ) ≤ C * (1 + T ^ κ) →
            (∀ i ∈ B, {u | u ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
              (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)) ∧ (F (u : ℂ)).re = 0}.Finite) ∧
            (∑ i ∈ B, ({u | u ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
              (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ)) ≤
                ε * T + ((k * M * B.card : ℕ) : ℝ) := by
  classical
  obtain ⟨r, A, hr, _, hA, hOperator⟩ := filtered_perturbation_operator_uniform_bound k hρ
  obtain ⟨l, hl, hl₁, hTail⟩ := filtered_gaussian_cell_subfamily_uniform_count k hκ hκ₁
    (half_pos hc₀) hr hε D
  obtain ⟨E₀, hE₀, hNull, hCore⟩ := measurable_exception_of_ae sparse_filtered_distinct_root_count_ae
  have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by
    change (gaussianCoefficientMeasure E₀).toReal = 0
    rw [hNull, ENNReal.toReal_zero]
  have hκPos : 0 < κ := by linarith only [hκ]
  refine ⟨l, hl, hl₁, ?_⟩
  intro M hM C G hC hG
  have hCM : 0 < C * (M : ℝ) := mul_pos hC (Nat.cast_pos.mpr hM)
  have hGM : 0 < G * (M : ℝ) := mul_pos hG (Nat.cast_pos.mpr hM)
  filter_upwards [hTail (C * (M : ℝ)) (G * (M : ℝ)) hCM hGM,
    eventually_stretched_exponential_absorb hκPos hc₀ A, eventually_ge_atTop (1 : ℝ)]
    with T hTail hAbsorb hT
  intro N hN n a ha
  let b := a + (l * (M : ℝ)) * (N : ℝ)
  let P := sparseAnnihilator n
  have hP : P ≠ 0 := sparseAnnihilator_nonzero n
  have hDegree : P.natDegree ≤ k := (sparseAnnihilator_degree n).le
  have hNM : ((N * M : ℕ) : ℝ) ≤ (G * (M : ℝ)) * (1 + T) := by
    have h := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    push_cast
    nlinarith only [h]
  have hGrid (q : Fin (N * M)) : realIntervalCellLeft a l q.val ∈ Icc a b := by
    have hq : (q.val : ℝ) ≤ (N : ℝ) * (M : ℝ) := by exact_mod_cast q.isLt.le
    have hUpper := mul_le_mul_of_nonneg_left hq hl.le
    have hLower := mul_nonneg hl.le (Nat.cast_nonneg q.val : (0 : ℝ) ≤ q.val)
    dsimp only [realIntervalCellLeft, b]
    exact ⟨by linarith only [hLower], by nlinarith only [hUpper]⟩
  obtain ⟨E, hMeas, hProb, hEvent⟩ := hTail (N * M) hNM P hP hDegree a b ha hGrid
  refine ⟨E ∪ E₀, hMeas.union hE₀, ?_, ?_⟩
  · exact (measureReal_union_le E E₀).trans (by simpa only [hNullReal, add_zero] using hProb)
  · intro sample hSample c F H hF hReal hH hBound hLocal B hB
    have hs : sample ∉ E := fun h => hSample (Or.inl h)
    have hs₀ : sample ∉ E₀ := fun h => hSample (Or.inr h)
    have hU : 0 ≤ T ^ κ := Real.rpow_nonneg (zero_le_one.trans hT) κ
    by_cases hBEmpty : B = ∅
    · subst B
      constructor
      · intro i hi
        exact (Finset.notMem_empty i hi).elim
      · simp only [Finset.sum_empty, Finset.card_empty, Nat.mul_zero, Nat.cast_zero, add_zero]
        exact mul_nonneg hε.le (zero_le_one.trans hT)
    let S := fineCellsAbove B M
    have hSPos : 0 < S.card := by
      rw [fineCellsAbove_card]
      exact Nat.mul_pos (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBEmpty)) hM
    have hSBound : (S.card : ℝ) ≤ (C * (M : ℝ)) * (1 + T ^ κ) := by
      rw [fineCellsAbove_card]
      push_cast
      have h := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
      nlinarith only [h]
    let Hf := filteredJetPerturbation k P H
    obtain ⟨hHA, hHB⟩ := hOperator P hP hDegree a b ha H hH (Real.exp (-c₀ * T ^ κ)) (Real.exp_pos _).le hBound
    have hHfBound : ∀ z ∈ closedRealTube a b r, ‖Hf z‖ ≤ Real.exp (-(c₀ / 2) * T ^ κ) :=
      fun z hz => (hHB z hz).trans hAbsorb.le
    obtain ⟨hRegular, hCost⟩ := hEvent sample hs S hSPos hSBound Hf hHA hHfBound
    have hReg (q : Fin (N * M)) (hq : q ∈ S) :
        RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + Hf)
          (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) := by
      have hq' : q ∈ (S : Set (Fin (N * M))) := hq
      rw [← S.range_orderEmbOfFin rfl] at hq'
      obtain ⟨j, rfl⟩ := hq'
      exact hRegular j
    have hCost' : (∑ q ∈ S, (analyticRealIntervalMultiplicity
        (filteredGaussianComplexProcess P sample + Hf) (realIntervalCellLeft a l q.val)
          (realIntervalCellLeft a l q.val + l) : ℝ)) ≤ ε * T := by
      rw [← sum_ordered_finset S]
      exact hCost
    have hInside (q : Fin (N * M)) :
        Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ⊆ Icc a b := by
      intro u hu
      have hq : (q.val : ℝ) + 1 ≤ (N : ℝ) * (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.isLt
      have hUpper := mul_le_mul_of_nonneg_left hq hl.le
      have hLower := mul_nonneg hl.le (Nat.cast_nonneg q.val : (0 : ℝ) ≤ q.val)
      dsimp only [realIntervalCellLeft] at hu
      dsimp only [b]
      exact ⟨by linarith only [hu.1, hLower], by nlinarith only [hu.2, hUpper]⟩
    have hFine (q : Fin (N * M)) (hq : q ∈ S) :
        {u | u ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ∧ (F (u : ℂ)).re = 0}.Finite ∧
        {u | u ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ∧ (F (u : ℂ)).re = 0}.ncard ≤
          analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + Hf)
            (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) + k := by
      have hLeft : 2 ≤ realIntervalCellLeft a l q.val := ha.trans (hGrid q).1
      have hHAt (u : ℝ) (hu : u ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l)) :
          AnalyticAt ℂ H (u : ℂ) := hH _ ⟨u, hInside q hu, by simpa only [sub_self, norm_zero] using hρ.le⟩
      have hh := hCore sample hs₀ k c n F H (realIntervalCellLeft a l q.val)
        (realIntervalCellLeft a l q.val + l) hLeft hF hReal hHAt
          (fun u hu => hLocal u (hInside q hu)) (hReg q hq)
      have he : {u | u ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ∧ F (u : ℂ) = 0} =
          {u | u ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ∧ (F (u : ℂ)).re = 0} := by
        ext u
        constructor
        · rintro ⟨hu, hz⟩
          exact ⟨hu, by rw [hz]; rfl⟩
        · rintro ⟨hu, hz⟩
          exact ⟨hu, Complex.ext hz (hReal u (by linarith only [hLeft, hu.1]))⟩
      rw [he] at hh
      exact hh
    have hCoarse := root_count_coarse_subfamily_le_fine hl hM B (fun q hq => (hFine q hq).1)
    refine ⟨hCoarse.1, ?_⟩
    have hSumFine : (∑ q ∈ S, ({u | u ∈ Icc (realIntervalCellLeft a l q.val)
        (realIntervalCellLeft a l q.val + l) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ)) ≤ ε * T + (k : ℝ) * (S.card : ℝ) := by
      calc
        _ ≤ ∑ q ∈ S, ((analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + Hf)
            (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) : ℝ) + (k : ℝ)) :=
          sum_le_sum (fun q hq => by exact_mod_cast (hFine q hq).2)
        _ = (∑ q ∈ S, (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + Hf)
            (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) : ℝ)) + (k : ℝ) * (S.card : ℝ) := by
          rw [sum_add_distrib]
          simp only [sum_const, nsmul_eq_mul]
          ring
        _ ≤ _ := add_le_add hCost' (le_refl _)
    have hCoarseReal : (∑ i ∈ B, ({u | u ∈ Icc (realIntervalCellLeft a (l * (M : ℝ)) i.val)
        (realIntervalCellLeft a (l * (M : ℝ)) (i.val + 1)) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ)) ≤
        ∑ q ∈ S, ({u | u ∈ Icc (realIntervalCellLeft a l q.val) (realIntervalCellLeft a l q.val + l) ∧
          (F (u : ℂ)).re = 0}.ncard : ℝ) := by exact_mod_cast hCoarse.2
    refine hCoarseReal.trans (hSumFine.trans_eq ?_)
    rw [fineCellsAbove_card]
    push_cast
    ring

end KacFiniteMomentLimitSet
