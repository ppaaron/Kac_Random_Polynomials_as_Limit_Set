import KacFiniteMomentLimitSet.SparseTransitionFamilyCount
import KacFiniteMomentLimitSet.SparseTransitionGridBudget
import KacFiniteMomentLimitSet.SparseOffTransitionCells
import KacFiniteMomentLimitSet.GaussianUnitRealCaps
import KacFiniteMomentLimitSet.GaussianRealIntervalSup
import KacFiniteMomentLimitSet.TwoBadPartitionRootCount
import KacFiniteMomentLimitSet.FiniteGridRootSet
import KacFiniteMomentLimitSet.BadCellRootBudget
import KacFiniteMomentLimitSet.GaussianPartitionTransversality

set_option autoImplicit false

open MeasureTheory Set Filter Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem sparse_gaussian_comparison_grid (k : ℕ) (hk : 0 < k) {κ c₀ ρ ε G : ℝ}
    (hκ : 3 / 4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hε : 0 < ε) (hG : 0 < G) (D : ℝ) :
    ∃ L : ℝ, 0 < L ∧ 1 / 16 ≤ L ∧ L ≤ 1 ∧
      ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ n : Fin k → ℕ, ∀ a : ℝ, 2 ≤ a →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 6 * Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ c : Fin k → ℝ, ∀ F H : ℂ → ℂ,
          (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
          (∀ u : ℝ, 0 < u → (F (u : ℂ)).im = 0) →
          AnalyticOnNhd ℂ H (closedRealTube a (a + L * (N : ℝ) + 4) ρ) →
          (∀ z ∈ closedRealTube a (a + L * (N : ℝ) + 4) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
          (∀ u ∈ Icc a (a + L * (N : ℝ) + 4), (H (u : ℂ)).im = 0) →
          (∀ u ∈ Icc a (a + L * (N : ℝ)), F =ᶠ[𝓝 (u : ℂ)]
            (fun z => gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z)) →
          {u | u ∈ Icc a (a + L * (N : ℝ)) ∧ (F (u : ℂ)).re = 0}.Finite ∧
            ({u | u ∈ Icc a (a + L * (N : ℝ)) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ) ≤
              ({u | u ∈ Icc a (a + L * (N : ℝ)) ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) + ε * T := by
  classical
  have hκPos : 0 < κ := by linarith only [hκ]
  have hκHalf : 1 / 2 < κ := by linarith only [hκ]
  have hQuarter : 0 < ε / 4 := by positivity
  obtain ⟨l, hl, hl₁, hTransition⟩ := sparse_transition_family_uniform_count k hκHalf hκ₁ hc₀ hρ hQuarter D
  let M := gridCoarseningFactor l
  have hM : 0 < M := (gridCoarseningFactor_bounds hl hl₁).1
  let L := l * (M : ℝ)
  have hL : 0 < L := mul_pos hl (Nat.cast_pos.mpr hM)
  have hLlo : 1 / 16 ≤ L := (gridCoarseningFactor_bounds hl hl₁).2.1
  have hLhi : L ≤ 1 := (gridCoarseningFactor_bounds hl hl₁).2.2
  let C := sparseTransitionGridConstant k c₀ L 4
  have hC : 0 < C := sparseTransitionGridConstant_pos k hc₀ hL (by norm_num)
  let r : ℝ := min ρ (1 / 1000)
  have hr : 0 < r := lt_min hρ (by norm_num)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrSmall : r ≤ 1 / 1000 := min_le_right _ _
  obtain ⟨J, hJ, hUnit⟩ := gaussian_unit_real_uniform_caps hr
  obtain ⟨η, hη, hBadBudget⟩ := eventually_bad_cell_root_budget (Nat.cast_pos.mpr hJ) (half_pos hε)
  obtain ⟨Btest, hBtest, hTest⟩ := gaussian_partition_uniform_transversality hκ hη
    (by positivity : 0 < c₀ / 4) hG D
  obtain ⟨E₀, hE₀, hNull, hPath⟩ := measurable_exception_of_ae gaussianComplexSechSeries_real_agreement_ae
  have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by
    change (gaussianCoefficientMeasure E₀).toReal = 0
    rw [hNull, ENNReal.toReal_zero]
  have hSup := gaussian_real_interval_sup_tail (half_pos hκPos) hG D
  have hOff := sparse_off_transition_cell_comparison k hκPos hc₀ hr hrρ hrSmall
  have hRolle := eventually_sublinear_cell_root_loss hκPos hκ₁ hC hQuarter (k * M)
  refine ⟨L, hL, hLlo, hLhi, ?_⟩
  filter_upwards [hTransition M hM C G hC hG, hUnit κ (c₀ / 2) G hκ (half_pos hc₀) hG D,
    hTest, hSup, hOff, hBadBudget, hRolle, eventually_ge_atTop (1 : ℝ)]
    with T hTransition hUnit hTest hSup hOff hBadBudget hRolle hT
  intro N hN n a ha
  let b := a + L * (N : ℝ)
  let x : ℕ → ℝ := realIntervalCellLeft a L
  have hx (j : ℕ) : 1 / 16 ≤ x (j + 1) - x j ∧ x (j + 1) - x j ≤ 1 := by
    dsimp only [x]
    rw [realIntervalCellLeft_add_one, add_sub_cancel_left]
    exact ⟨hLlo, hLhi⟩
  have hxMono : Monotone x := monotone_nat_of_le_succ (fun j => by linarith only [(hx j).1])
  have hOrigins (i : Fin N) : 2 ≤ x i.val :=
    ha.trans (le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _)))
  have hab : a ≤ b := le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _))
  have hLength : b - a ≤ G * (1 + T) := by
    have h := mul_le_mul_of_nonneg_right hLhi (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    dsimp only [b]
    nlinarith only [h, hN]
  obtain ⟨Etr, hEtr, hPtr, hTr⟩ := hTransition N hN n a ha
  obtain ⟨Eu, hEu, hPu, hU⟩ := hUnit N hN (fun i => x i.val) hOrigins
  obtain ⟨Ej, hEj, hPj, hJet⟩ := hTest N hN x hx
  obtain ⟨Es, hEs, hPs, hS⟩ := hSup a b ha hab hLength
  refine ⟨Etr ∪ Eu ∪ Ej ∪ Es ∪ E₀, (((hEtr.union hEu).union hEj).union hEs).union hE₀, ?_, ?_⟩
  · have h₁ := (measureReal_union_le Etr Eu).trans (add_le_add hPtr hPu)
    have h₂ := (measureReal_union_le (Etr ∪ Eu) Ej).trans (add_le_add h₁ hPj)
    have h₃ := (measureReal_union_le (Etr ∪ Eu ∪ Ej) Es).trans (add_le_add h₂ hPs)
    have h₄ := (measureReal_union_le (Etr ∪ Eu ∪ Ej ∪ Es) E₀).trans (add_le_add h₃ (le_of_eq hNullReal))
    exact h₄.trans_eq (by ring)
  · intro sample hSample c F H hF hReal hH hBound hHReal hLocal
    have hsTr : sample ∉ Etr := fun h => hSample (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hsU : sample ∉ Eu := fun h => hSample (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hsJ : sample ∉ Ej := fun h => hSample (Or.inl (Or.inl (Or.inr h)))
    have hsS : sample ∉ Es := fun h => hSample (Or.inl (Or.inr h))
    have hs₀ : sample ∉ E₀ := fun h => hSample (Or.inr h)
    let δ : ℝ := Real.exp (-(c₀ / 4) * T ^ κ)
    let m : ℕ := gaussianCellJetGridSize Btest T δ
    let Jbad : Finset (Fin N) := Finset.univ.filter (fun i => sample ∈ gaussianCellTestBad x m δ i.val)
    have hJCard : Jbad.card ≤ 64 * smallJetCellThreshold η T := (hJet sample hsJ).1
    have hGood (i : Fin N) (hi : i ∉ Jbad) :
        δ < |gaussianRegularProcess (x i.val) sample| ∧ δ < |gaussianRegularProcess (x i.val + L) sample| ∧
        ∀ u ∈ Icc (x i.val) (x i.val + L), |gaussianRegularProcess u sample| ≤ δ →
          δ ≤ |deriv (fun t => gaussianRegularProcess t sample) u| := by
      have hNo : sample ∉ gaussianCellTestBad x m δ i.val := fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hh := (hJet sample hsJ).2 i hNo
      simpa only [x, realIntervalCellLeft_add_one] using hh
    obtain ⟨B, hB, hAway⟩ := sparse_transition_sublinear_grid_cover (N := N) (κ := κ) (T := T)
      (d := 4) hk c n ha hL hc₀ (by norm_num) (zero_le_one.trans hT)
    let q := J * localRootThreshold T
    have hOffCells := hOff N q L a hL hLhi ha sample (hPath sample hs₀) c n F H hF hH hBound hHReal hLocal
      (hS sample hsS) (hU sample hsU) B Jbad hGood hAway
    have hTube : closedRealTube a b ρ ⊆ closedRealTube a (b + 4) ρ := by
      rintro z ⟨u, hu, hz⟩
      exact ⟨u, ⟨hu.1, by linarith only [hu.2]⟩, hz⟩
    have hTransitionCount := hTr sample hsTr c F H hF hReal (hH.mono hTube)
      (fun z hz => hBound z (hTube hz)) hLocal B hB
    have hCells (i : Fin N) : {u | u ∈ Icc (x i.val) (x i.val + L) ∧ (F (u : ℂ)).re = 0}.Finite := by
      by_cases hi : i ∈ B
      · have hh := hTransitionCount.1 i hi
        simpa only [x, realIntervalCellLeft_add_one] using hh
      · exact (hOffCells i hi).1
    have hFinite := finite_grid_root_set hL N hCells
    have hFinite' : {u | u ∈ Icc (x 0) (x N) ∧ (F (u : ℂ)).re = 0}.Finite := by
      simpa only [x, realIntervalCellLeft, Nat.cast_zero, mul_zero, add_zero] using hFinite
    have hGaussian := gaussianRegularProcess_compact_zeros_finite sample (Icc (x 0) (x N)) isCompact_Icc
    have hPart := zero_ncard_fin_partition_le_two_bad_sets hxMono N q B Jbad hGaussian hFinite'
      (fun i hi hj => by simpa only [x, realIntervalCellLeft_add_one] using (hOffCells i hi).2.2 hj)
      (fun i hi _ => by simpa only [x, realIntervalCellLeft_add_one] using (hOffCells i hi).2.1)
    have hPartReal : ({u | u ∈ Icc (x 0) (x N) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ) ≤
        ({u | u ∈ Icc (x 0) (x N) ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) + 1 +
          (∑ i ∈ B, ({u | u ∈ Icc (x i.val) (x (i.val + 1)) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ)) +
            (q : ℝ) * (Jbad.card : ℝ) := by exact_mod_cast hPart
    have hTransBound : (∑ i ∈ B, ({u | u ∈ Icc (x i.val) (x (i.val + 1)) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ)) ≤
        (ε / 2) * T := by
      have hLoss := hRolle B.card hB
      have hLoss' : ((k * M * B.card : ℕ) : ℝ) ≤ (ε / 4) * T := by exact_mod_cast hLoss
      have hh := hTransitionCount.2
      change (∑ i ∈ B, ({u | u ∈ Icc (x i.val) (x (i.val + 1)) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ)) ≤ _ at hh
      linarith only [hh, hLoss']
    have hBadBound : 1 + (q : ℝ) * (Jbad.card : ℝ) ≤ (ε / 2) * T := by
      have hCard : (Jbad.card : ℝ) ≤ 64 * (smallJetCellThreshold η T : ℝ) := by exact_mod_cast hJCard
      have hMul := mul_le_mul_of_nonneg_left hCard (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
      have hNonneg : 0 ≤ (J : ℝ) * (localRootThreshold T : ℝ) * (smallJetCellThreshold η T : ℝ) := by positivity
      have hNorm : (q : ℝ) = (J : ℝ) * (localRootThreshold T : ℝ) := by dsimp only [q]; push_cast; rfl
      rw [hNorm] at hMul
      rw [hNorm]
      nlinarith only [hMul, hNonneg, hBadBudget]
    refine ⟨hFinite, ?_⟩
    have hh : ({u | u ∈ Icc (x 0) (x N) ∧ (F (u : ℂ)).re = 0}.ncard : ℝ) ≤
        ({u | u ∈ Icc (x 0) (x N) ∧ gaussianRegularProcess u sample = 0}.ncard : ℝ) + ε * T := by
      linarith only [hPartReal, hTransBound, hBadBound]
    simpa only [x, realIntervalCellLeft, Nat.cast_zero, mul_zero, add_zero] using hh

end KacFiniteMomentLimitSet
