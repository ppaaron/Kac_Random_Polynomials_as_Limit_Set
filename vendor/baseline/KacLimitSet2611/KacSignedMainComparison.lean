import KacLimitSet2611.KacMainLocalCounts
import KacLimitSet2611.KacMainPartitionBadCount
import KacLimitSet2611.KacMainComparisonRate
import KacLimitSet2611.PartitionPerturbationCount
import KacLimitSet2611.KacSechIntervalCount

/-! The full main-window comparison for one sign follows from the
short-cell estimates and the summable Gaussian tests. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_kacReciprocal_signed_mainWindow_count_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    {σ β : ℝ} (hσ : |σ|=1) (hβ₀ : (3:ℝ)/4 < β) (hβ₁ : β < 1)
    (hP : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))) n≠0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      ((realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))) n)
        (Icc (Real.tanh (kacMainWindowStart β n)) (Real.tanh (gaussianFiniteCoreEndpoint n))):ℝ)-
        (gaussianIntervalZeroCount (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n)
          (gaussianSignedDegreeRow σ n (g ω)):ℝ))/Real.log (n:ℝ)) atTop (𝓝 0) := by
  classical
  let M := kacMainPartitionCount β
  let x := kacMainPartitionPoint β
  let a (n : ℕ) (j : Fin (M n)) := x n j.val
  let b (n : ℕ) (j : Fin (M n)) := x n (j.val+1)
  let X (n : ℕ) (ω : Ω) := signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))
  let G (n : ℕ) (ω : Ω) := gaussianSignedDegreeRow σ n (g ω)
  let κ := (β+3/4)/2
  have hκ : (3:ℝ)/4 < κ := by unfold κ; linarith only [hβ₀]
  have hκβ : κ < β := by unfold κ; linarith only [hβ₀]
  have hβ : 0 < β := by linarith only [hβ₀]
  have hG (n : ℕ) : MeasurePreserving (G n) μ gaussianCoefficientMeasure :=
    (gaussianSignedDegreeRow_measurePreserving hσ n).comp hg
  have hMs : ∀ᶠ n : ℕ in atTop, M n ≤ n+1 :=
    (eventually_kacMainPartition_spec hβ₁).mono (fun _ h => h.2.1)
  have hgeom := eventually_kacMainPartition_geometry hβ₁
  have hcountG := ae_gaussian_row_shortCell_zeroCounts_lt_threshold G hG M hMs a b
    (show (0:ℝ)<1/8 by norm_num) (by norm_num)
    (hgeom.mono (fun n hn (j : Fin (M n)) =>
      ⟨by change x n j.val ≤ x n (j.val+1); linarith only [(hn j).2.2.1],
        (hn j).2.2.2⟩))
  have hcountP := ae_kacReciprocal_signed_shortCell_zeroCounts_lt_threshold ξ g hg hc
    hβ₀ hβ₁.le hσ M hMs a b (show (0:ℝ)<1/16 by norm_num) hgeom
  obtain ⟨B,hB,hD⟩ := exists_ae_gaussian_row_unit_derivative_bound G hG M a hMs
  have hbad := ae_all_iff.mpr (fun p : ℕ => ae_gaussian_mainPartition_badCount_le G hG hB hβ₁ hκ
    (show 0 < 1/((p:ℝ)+1) by positivity))
  have hc1 := ae_kacReciprocal_C1_close_to_bilateralGaussian ξ g hg hc hβ hβ₁.le hκβ
  have hGpath := hg.quasiMeasurePreserving.ae (ae_gaussianSignedDegreeRow_regularProcess hσ)
  filter_upwards [hP,hcountG,hcountP,hD,hbad,hc1,hGpath] with ω hPol hGcap hPcap hDω hbadω hcω hpath
  apply tendsto_div_log_zero_of_main_count_bounds
  intro p
  filter_upwards [eventually_kacMainPartition_spec hβ₁,hPol,hGcap,hPcap,hDω,hbadω p,hcω]
    with n hspec hP₀ hG₀ hP₁ hder hB₀ hclo
  obtain ⟨_,_,_,hmon,h0,hend,hstep⟩ := hspec
  let f (u : ℝ) := gaussianRegularProcess u (G n ω)
  let Q := kacSechEval (X n ω) n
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
  have hQ : Continuous Q := by
    unfold Q kacSechEval
    simp only [←kacPolynomial_eval]
    exact (Real.continuous_cosh.inv₀ (fun u => (Real.cosh_pos u).ne')).mul
      ((kacPolynomial (X n ω) n).continuous.comp (continuous_iff_continuousAt.mpr (fun u => (analyticAt_real_tanh u).continuousAt)))
  have hfd : ContDiff ℝ 2 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    exact (gaussianRegularProcess_analytic (G n ω) u (mem_univ u)).contDiffAt
  have hfpath : f=(fun u => gaussianDegreeProcess (n:ℤ) (σ*u) (g ω)) := funext (hpath n)
  have hclose (t : ℝ) (ht : t∈Icc (x n 0) (x n (M n))) :
      |f t-Q t| < δ ∧ |deriv f t-deriv Q t| < δ := by
    have ht' : t∈Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n) :=
      ⟨h0 ▸ ht.1,hend ▸ ht.2⟩
    rw [hfpath]
    simpa only [abs_sub_comm] using (hclo σ hσ t ht')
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
  have hcap (i : ℕ) (hi : i < M n) :
      {t | t∈Icc (x n i) (x n (i+1)) ∧ f t=0}.ncard ≤ gaussianMainCellRootThreshold n ∧
        {t | t∈Icc (x n i) (x n (i+1)) ∧ Q t=0}.ncard ≤ gaussianMainCellRootThreshold n := by
    let j : Fin (M n) := ⟨i,hi⟩
    refine ⟨(hG₀ j).le,?_⟩
    change {t | t∈Icc (x n i) (x n (i+1)) ∧ kacSechEval (X n ω) n t=0}.ncard ≤ _
    rw [ncard_kacSechEval_interval_eq_realRootCount hP₀]
    exact (hP₁ j).le
  have h := abs_ncard_partition_le_of_cellwise_perturbation hf hQ hmon (M n)
    (gaussianMainCellRootThreshold n) bad (kacMainTolerance_pos κ n)
    (gaussianIntervalZeroCount_finite _ _ _) (kacSechEval_interval_zeroSet_finite hP₀ _ _)
    hclose hgood hcap
  rw [h0,hend] at h
  change |(gaussianIntervalZeroCount (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n) (G n ω):ℝ)-
    ({t | t∈Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n) ∧
      kacSechEval (X n ω) n t=0}.ncard:ℝ)| ≤ _ at h
  rw [ncard_kacSechEval_interval_eq_realRootCount hP₀,abs_sub_comm] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hBcast (by positivity)) _)

end KacLimitSet2611
