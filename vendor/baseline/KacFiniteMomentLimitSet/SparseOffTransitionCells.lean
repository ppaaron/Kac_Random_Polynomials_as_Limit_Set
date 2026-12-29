import KacFiniteMomentLimitSet.SparseSmallTubePerturbation
import KacFiniteMomentLimitSet.SparseComparisonBudgets
import KacFiniteMomentLimitSet.LocalAnalyticRealComparison

set_option autoImplicit false

open Set Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem realIntervalCellLeft_add_one (a L : ℝ) (j : ℕ) :
    realIntervalCellLeft a L (j + 1) = realIntervalCellLeft a L j + L := by
  simp only [realIntervalCellLeft, Nat.cast_add, Nat.cast_one]
  ring

theorem sparse_off_transition_cell_comparison (k : ℕ) {κ c₀ ρ r : ℝ}
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hr : 0 < r) (hrρ : r ≤ ρ) (hrSmall : r ≤ 1 / 1000) :
    ∀ᶠ T : ℝ in atTop, ∀ N q : ℕ, ∀ L a : ℝ, 0 < L → L ≤ 1 → 2 ≤ a →
      ∀ sample : ℕ → ℝ,
      (∀ t : ℝ, gaussianComplexSechSeries sample (t : ℂ) = (gaussianRegularProcess t sample : ℂ)) →
      ∀ c : Fin k → ℝ, ∀ n : Fin k → ℕ, ∀ F H : ℂ → ℂ,
      (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
      AnalyticOnNhd ℂ H (closedRealTube a (a + L * (N : ℝ) + 4) ρ) →
      (∀ z ∈ closedRealTube a (a + L * (N : ℝ) + 4) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
      (∀ u ∈ Icc a (a + L * (N : ℝ) + 4), (H (u : ℂ)).im = 0) →
      (∀ u ∈ Icc a (a + L * (N : ℝ)), F =ᶠ[𝓝 (u : ℂ)]
        (fun z => gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z)) →
      (∀ u ∈ Icc a (a + L * (N : ℝ)), |gaussianRegularProcess u sample| ≤ Real.exp (T ^ (κ / 2))) →
      (∀ i : Fin N, ∀ P : ℂ → ℂ,
        AnalyticOnNhd ℂ P (closedRealTube (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + 2) r) →
        (∀ z ∈ closedRealTube (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + 2) r,
          ‖P z‖ ≤ Real.exp (-(c₀ / 2) * T ^ κ)) →
        (∀ u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + 2), (P (u : ℂ)).im = 0) →
        {u | u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + 1) ∧
          gaussianRegularProcess u sample + (P (u : ℂ)).re = 0}.Finite ∧
        {u | u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + 1) ∧
          gaussianRegularProcess u sample + (P (u : ℂ)).re = 0}.ncard ≤ q) →
      ∀ B G : Finset (Fin N),
      (∀ i : Fin N, i ∉ G →
        Real.exp (-(c₀ / 4) * T ^ κ) < |gaussianRegularProcess (realIntervalCellLeft a L i.val) sample| ∧
        Real.exp (-(c₀ / 4) * T ^ κ) < |gaussianRegularProcess (realIntervalCellLeft a L i.val + L) sample| ∧
        ∀ u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L),
          |gaussianRegularProcess u sample| ≤ Real.exp (-(c₀ / 4) * T ^ κ) →
            Real.exp (-(c₀ / 4) * T ^ κ) ≤ |deriv (fun t => gaussianRegularProcess t sample) u|) →
      (∀ i : Fin N, i ∉ B →
        (∀ u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L + 4),
          |sparseTanhProfile c n u| < Real.exp (-2 * c₀ * T ^ κ)) ∨
        (∀ u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L + 4),
          Real.exp (2 * c₀ * T ^ κ) < |sparseTanhProfile c n u|)) →
      ∀ i : Fin N, i ∉ B →
        {u | u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ (F (u : ℂ)).re = 0}.Finite ∧
        {u | u ∈ Icc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ (F (u : ℂ)).re = 0}.ncard ≤ q ∧
        (i ∉ G → {u | u ∈ Ioc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ (F (u : ℂ)).re = 0}.ncard ≤
          {u | u ∈ Ioc (realIntervalCellLeft a L i.val) (realIntervalCellLeft a L i.val + L) ∧ gaussianRegularProcess u sample = 0}.ncard) := by
  have hSmall := eventually_sparse_small_tube_perturbation k hκ hc₀ hrSmall hrρ
  have hC1 := eventually_analytic_tube_real_C1_small hκ (half_pos hc₀) hr
  filter_upwards [hSmall, hC1, eventually_sparse_large_separation hκ hc₀]
    with T hSmall hC1 hSeparation
  intro N q L a hL hL₁ ha sample hPath c n F H hF hH hBound hReal hLocal hSup hCaps B G hGood hOff i hi
  let u := realIntervalCellLeft a L i.val
  have hu : 2 ≤ u := ha.trans (le_add_of_nonneg_right (mul_nonneg hL.le (Nat.cast_nonneg _)))
  have hI : Icc u (u + L) ⊆ Icc a (a + L * (N : ℝ)) := by
    intro t ht
    have hIdx : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hMul := mul_le_mul_of_nonneg_left hIdx hL.le
    have hNonneg := mul_nonneg hL.le (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)
    dsimp only [u, realIntervalCellLeft] at ht
    exact ⟨by linarith only [ht.1, hNonneg], by nlinarith only [ht.2, hMul]⟩
  have hExt : Icc u (u + 2) ⊆ Icc a (a + L * (N : ℝ) + 4) := by
    intro t ht
    have hiN : (i.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr i.isLt.le
    have hMul := mul_le_mul_of_nonneg_left hiN hL.le
    have hNonneg := mul_nonneg hL.le (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)
    dsimp only [u, realIntervalCellLeft] at ht
    exact ⟨by linarith only [ht.1, hNonneg], by nlinarith only [ht.2, hMul]⟩
  have hTube : closedRealTube u (u + 2) ρ ⊆ closedRealTube a (a + L * (N : ℝ) + 4) ρ := by
    rintro z ⟨t, ht, hz⟩
    exact ⟨t, hExt ht, hz⟩
  have hEq (t : ℝ) (ht : t ∈ Icc u (u + L)) :
      (F (t : ℂ)).re = gaussianRegularProcess t sample + (sparseComplexTanhProfile c n (t : ℂ) + H (t : ℂ)).re := by
    have he := congrArg Complex.re (hLocal t (hI ht)).eq_of_nhds
    rw [hPath t] at he
    simp only [Complex.add_re, Complex.ofReal_re] at he ⊢
    linarith only [he]
  rcases hOff i hi with hLow | hHigh
  · let P := sparseComplexTanhProfile c n + H
    have hLow' : ∀ t ∈ Icc u (u + 2 + 2), |sparseTanhProfile c n t| ≤ Real.exp (-2 * c₀ * T ^ κ) := by
      intro t ht
      exact (hLow t ⟨ht.1, by linarith only [ht.2, hL]⟩).le
    obtain ⟨hPA, hPB⟩ := hSmall c n u 2 hu hLow' H (hH.mono hTube) (fun z hz => hBound z (hTube hz))
    have hPReal : ∀ t ∈ Icc u (u + 2), (P (t : ℂ)).im = 0 := by
      intro t ht
      simp only [P, Pi.add_apply, sparseComplexTanhProfile_ofReal, Complex.add_im,
        Complex.ofReal_im, hReal t (hExt ht), add_zero]
    have hCap := hCaps i P hPA hPB hPReal
    have hTransfer := root_count_le_of_interval_agreement
      (show Icc u (u + L) ⊆ Icc u (u + 1) from Icc_subset_Icc le_rfl (by linarith only [hL₁]))
      hEq hCap.1
    refine ⟨hTransfer.1, hTransfer.2.trans hCap.2, ?_⟩
    intro hiG
    obtain ⟨hLeft, hRight, hTrans⟩ := hGood i hiG
    have hClose : ∀ t ∈ Icc u (u + L),
        |gaussianRegularProcess t sample - (F (t : ℂ)).re| < Real.exp (-(c₀ / 4) * T ^ κ) ∧
          |deriv (fun v => gaussianRegularProcess v sample) t - deriv (fun v : ℝ => (F (v : ℂ)).re) t| <
            Real.exp (-(c₀ / 4) * T ^ κ) := by
      intro t ht
      have htUnit : t ∈ Icc u (u + 2) := ⟨ht.1, by linarith only [ht.2, hL₁]⟩
      have hPPoint : (t : ℂ) ∈ closedRealTube u (u + 2) r :=
        ⟨t, htUnit, by simpa only [sub_self, norm_zero] using hr.le⟩
      have hSmallC1 := hC1 u (u + 2) P hPA hPB t htUnit
      have hLocal' : F =ᶠ[𝓝 (t : ℂ)] (gaussianComplexSechSeries sample + P) := by
        filter_upwards [hLocal t (hI ht)] with z hz
        dsimp only [P, Pi.add_apply]
        rw [hz]
        ring
      have hDifference := gaussian_real_analytic_local_difference hPath hLocal' (hPA _ hPPoint)
      have hQuarter : (c₀ / 2) / 2 = c₀ / 4 := by ring
      rw [hQuarter] at hSmallC1
      rw [abs_sub_comm, hDifference.1, abs_sub_comm (deriv (fun v => gaussianRegularProcess v sample) t), hDifference.2]
      exact hSmallC1
    have hFCont : ContinuousOn (fun t : ℝ => (F (t : ℂ)).re) (Icc u (u + L)) := by
      intro t ht
      exact ((hF t (by linarith only [hu, ht.1])).differentiableAt.hasDerivAt.real_of_complex).continuousAt.continuousWithinAt
    exact (local_Ioc_ncard_eq_of_C1_close (by linarith only [hL]) (Real.exp_pos _)
      (gaussianRegularProcess_continuous sample).continuousOn hFCont hLeft hRight hClose hTrans).symm.le
  · have hNoRoot : ∀ t ∈ Icc u (u + L), (F (t : ℂ)).re ≠ 0 := by
      intro t ht
      have htGlobal := hI ht
      have htExt : t ∈ Icc a (a + L * (N : ℝ) + 4) := ⟨htGlobal.1, by linarith only [htGlobal.2]⟩
      have hPoint : (t : ℂ) ∈ closedRealTube a (a + L * (N : ℝ) + 4) ρ :=
        ⟨t, htExt, by simpa only [sub_self, norm_zero] using (hr.le.trans hrρ)⟩
      have hHValue : |(H (t : ℂ)).re| ≤ 1 :=
        ((Complex.abs_re_le_norm _).trans (hBound _ hPoint)).trans hSeparation.2
      have hLarge : Real.exp (T ^ (κ / 2)) + 1 < |sparseTanhProfile c n t| :=
        hSeparation.1.trans_lt (hHigh t ⟨ht.1, by linarith only [ht.2]⟩)
      have hh := real_sum_ne_zero_of_dominant (hSup t htGlobal) hHValue hLarge
      have he := hEq t ht
      rw [sparseComplexTanhProfile_ofReal, Complex.add_re, Complex.ofReal_re] at he
      simpa only [he, add_assoc] using hh
    have hEmpty : {t | t ∈ Icc u (u + L) ∧ (F (t : ℂ)).re = 0} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact hNoRoot t
    refine ⟨by rw [hEmpty]; exact Set.finite_empty, by rw [hEmpty, Set.ncard_empty]; omega, ?_⟩
    intro _
    have he : {t | t ∈ Ioc u (u + L) ∧ (F (t : ℂ)).re = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, hz⟩
      exact hNoRoot t (Ioc_subset_Icc_self ht) hz
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

end KacFiniteMomentLimitSet
