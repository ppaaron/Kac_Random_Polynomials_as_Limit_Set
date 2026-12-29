import KacLimitSet2611.KacMainWindowC1Comparison

/-! Comparison of two Gaussian rows on the same moving window. The rows
may be arbitrarily dependent. Rescaling by a nonzero constant preserves
the zeros of the comparison row. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_gaussian_rows_mainWindow_count_comparison_of_C1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G H : ℕ → Ω → ℕ → ℝ)
    (hG : ∀ n, MeasurePreserving (G n) μ gaussianCoefficientMeasure)
    (hH : ∀ n, MeasurePreserving (H n) μ gaussianCoefficientMeasure)
    {c β κ : ℝ} (hc₀ : c≠0) (hβ₁ : β<1) (hκ : (3:ℝ)/4<κ)
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n),
        let f := fun u => gaussianRegularProcess u (G n ω)
        let q := fun u => c*gaussianRegularProcess u (H n ω)
        |f t-q t|<kacMainTolerance κ n ∧ |deriv f t-deriv q t|<kacMainTolerance κ n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      ((gaussianIntervalZeroCount (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n)
        (H n ω):ℝ) -
        (gaussianIntervalZeroCount (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n)
          (G n ω):ℝ))/Real.log (n:ℝ)) atTop (𝓝 0) := by
  classical
  let M := kacMainPartitionCount β
  let x := kacMainPartitionPoint β
  let a (n : ℕ) (j : Fin (M n)) := x n j.val
  let b (n : ℕ) (j : Fin (M n)) := x n (j.val+1)
  have hMs : ∀ᶠ n : ℕ in atTop, M n ≤ n+1 :=
    (eventually_kacMainPartition_spec hβ₁).mono (fun _ h => h.2.1)
  have hgeom := eventually_kacMainPartition_geometry hβ₁
  have hcountG := ae_gaussian_row_shortCell_zeroCounts_lt_threshold G hG M hMs a b
    (show (0:ℝ)<1/8 by norm_num) (by norm_num)
    (hgeom.mono (fun n hn (j : Fin (M n)) =>
      ⟨by change x n j.val ≤ x n (j.val+1); linarith only [(hn j).2.2.1],
        (hn j).2.2.2⟩))
  have hcountH := ae_gaussian_row_shortCell_zeroCounts_lt_threshold H hH M hMs a b
    (show (0:ℝ)<1/8 by norm_num) (by norm_num)
    (hgeom.mono (fun n hn (j : Fin (M n)) =>
      ⟨by change x n j.val ≤ x n (j.val+1); linarith only [(hn j).2.2.1],
        (hn j).2.2.2⟩))
  obtain ⟨B,hB,hD⟩ := exists_ae_gaussian_row_unit_derivative_bound G hG M a hMs
  have hbad := ae_all_iff.mpr (fun p : ℕ => ae_gaussian_mainPartition_badCount_le G hG hB hβ₁ hκ
    (show 0 < 1/((p:ℝ)+1) by positivity))
  filter_upwards [hcountG,hcountH,hD,hbad,hc] with ω hGcap hHcap hDω hbadω hcω
  apply tendsto_div_log_zero_of_main_count_bounds
  intro p
  filter_upwards [eventually_kacMainPartition_spec hβ₁,hGcap,hHcap,hDω,hbadω p,hcω]
    with n hspec hG₀ hH₀ hder hB₀ hclo
  obtain ⟨_,_,_,hmon,h0,hend,hstep⟩ := hspec
  let f (u : ℝ) := gaussianRegularProcess u (G n ω)
  let Q (u : ℝ) := c*gaussianRegularProcess u (H n ω)
  let δ := kacMainTolerance κ n
  let m := gaussianMainGridSize B κ n
  let E (j : Fin (M n)) := gaussianEndpointCellBad (a n j) (b n j) δ ∪
    gaussianGridJetCellBad (a n j) m δ
  let bad := (Finset.univ.filter (fun j : Fin (M n) => G n ω∈E j)).map Fin.valEmbedding
  have hBcast : (bad.card:ℝ) ≤ 64*(kacMainBadCellThreshold (1/((p:ℝ)+1)) n:ℝ) := by
    have hb : bad.card=gaussianMainPartitionBadCount B β κ n (G n ω) := by
      unfold bad
      rw [Finset.card_map]
      unfold gaussianMainPartitionBadCount finiteCandidateCellCount
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    rw [hb]
    exact_mod_cast hB₀
  have hf := gaussianRegularProcess_continuous (G n ω)
  have hQ : Continuous Q := continuous_const.mul (gaussianRegularProcess_continuous (H n ω))
  have hfd : ContDiff ℝ 2 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    exact (gaussianRegularProcess_analytic (G n ω) u (mem_univ u)).contDiffAt
  have hclose (t : ℝ) (ht : t∈Icc (x n 0) (x n (M n))) :
      |f t-Q t| < δ ∧ |deriv f t-deriv Q t| < δ := by
    have ht' : t∈Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n) :=
      ⟨h0 ▸ ht.1,hend ▸ ht.2⟩
    exact hclo t ht'
  have hgood (i : ℕ) (hi : i < M n) (hb : i∉bad) :
      δ < |f (x n i)| ∧ δ < |f (x n (i+1))| ∧
        ∀ t∈Icc (x n i) (x n (i+1)), |f t| ≤ δ → δ ≤ |deriv f t| := by
    let j : Fin (M n) := ⟨i,hi⟩
    have he : G n ω∉E j := fun h => hb (Finset.mem_map.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
    refine ⟨lt_of_not_ge (fun h => he (Or.inl ⟨0,?_⟩)),
      lt_of_not_ge (fun h => he (Or.inl ⟨1,?_⟩)),?_⟩
    · simpa only [endpointCandidateSite,Fin.val_zero,if_true] using h
    · simpa [endpointCandidateSite,j,a,b] using h
    · intro t ht hv
      refine le_of_not_gt (fun h => he (Or.inr ?_))
      have ht' : t∈Icc (a n j) (a n j+1) :=
        ⟨ht.1,by linarith only [ht.2,(hstep i).2]⟩
      exact exists_unitGridPoint_small_jet hfd ht'
        (mul_nonneg hB.le (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])))
        (gaussianMainGrid_mesh n) (hder j) hv h.le
  have hQzero (u v : ℝ) : {t | t∈Icc u v ∧ Q t=0} =
      {t | t∈Icc u v ∧ gaussianRegularProcess t (H n ω)=0} := by
    ext t
    simp [Q,hc₀]
  have hcap (i : ℕ) (hi : i < M n) :
      {t | t∈Icc (x n i) (x n (i+1)) ∧ f t=0}.ncard ≤ gaussianMainCellRootThreshold n ∧
        {t | t∈Icc (x n i) (x n (i+1)) ∧ Q t=0}.ncard ≤ gaussianMainCellRootThreshold n := by
    let j : Fin (M n) := ⟨i,hi⟩
    rw [hQzero]
    exact ⟨(hG₀ j).le,(hH₀ j).le⟩
  have hQfin : {t | t∈Icc (x n 0) (x n (M n)) ∧ Q t=0}.Finite := by
    rw [hQzero]
    exact gaussianIntervalZeroCount_finite _ _ _
  have h := abs_ncard_partition_le_of_cellwise_perturbation hf hQ hmon (M n)
    (gaussianMainCellRootThreshold n) bad (kacMainTolerance_pos κ n)
    (gaussianIntervalZeroCount_finite _ _ _) hQfin hclose hgood hcap
  rw [h0,hend,hQzero,abs_sub_comm] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hBcast (by positivity)) _)

end KacLimitSet2611
