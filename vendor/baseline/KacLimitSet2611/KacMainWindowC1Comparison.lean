import KacLimitSet2611.KacMainWindowLimsupTransfer

/-! The Gaussian window comparison only needs a quantitative C¹ estimate
and the original row's square-root prefix envelope. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

def KacReciprocalMainC1Approximation (β κ : ℝ) (ξ : ℕ → ℝ) (g : ℤ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, |σ|=1 →
    ∀ t∈Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n),
      let f := kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n
      let G := fun u => gaussianDegreeProcess (n:ℤ) (σ*u) g
      let δ := 2*Real.exp (-kacMainWindowStart κ n)
      |f t-G t|<δ ∧ |deriv f t-deriv G t|<δ

theorem ae_kacReciprocal_signed_mainWindow_count_comparison_of_C1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hpre : ∀ᵐ ω ∂μ, ∃ A≥0, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1, ∀ σ : ℝ, |σ|=1 →
      |∑ i∈Finset.range k,signedKacCoefficients σ (reverseKacCoefficients n (ξ ω)) i| ≤
        A*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1))
    {σ β : ℝ} (hσ : |σ|=1) (hβ₁ : β < 1)
    {κ : ℝ} (hκ : (3:ℝ)/4 < κ)
    (hc : ∀ᵐ ω ∂μ, KacReciprocalMainC1Approximation β κ (ξ ω) (g ω))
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
  have hcountP : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n),
      realRootCount (kacPolynomial (X n ω) n) (Icc (Real.tanh (a n j)) (Real.tanh (b n j))) <
        gaussianMainCellRootThreshold n := by
    have hpre' : ∀ᵐ ω ∂μ, ∃ A≥0, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1,
        |∑ i∈Finset.range k,X n ω i|≤A*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1) := by
      filter_upwards [hpre] with ω ⟨A,hA,h⟩
      exact ⟨A,hA,h.mono (fun _ hn k hk => hn k hk σ hσ)⟩
    have hval : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n), ∀ t∈Icc (a n j) (b n j),
        |kacSechEval (X n ω) n t-gaussianRegularProcess t (G n ω)|≤
          (1/2:ℝ)^(gaussianMainCellRootThreshold n) := by
      have hpath := hg.quasiMeasurePreserving.ae (ae_gaussianSignedDegreeRow_regularProcess hσ)
      filter_upwards [hc,hpath] with ω hp hpath
      filter_upwards [hp,hgeom,eventually_mainComparison_error_le_halfPow_threshold hκ]
        with n hn hgeo hmargin j t ht
      rw [hpath n t]
      exact ((hn σ hσ t ⟨(hgeo j).1.trans ht.1,ht.2.trans (hgeo j).2.1⟩).1.le).trans hmargin
    exact ae_perturbed_row_shortCell_zeroCounts_lt_threshold X G hG M hMs a b
      (show (0:ℝ)<1/16 by norm_num)
      (hgeom.mono (fun n hn j => ⟨(Real.rpow_nonneg (Real.log_natCast_nonneg n) β).trans (hn j).1,
        (hn j).2.2.1,(hn j).2.2.2⟩)) hpre' hval
  obtain ⟨B,hB,hD⟩ := exists_ae_gaussian_row_unit_derivative_bound G hG M a hMs
  have hbad := ae_all_iff.mpr (fun p : ℕ => ae_gaussian_mainPartition_badCount_le G hG hB hβ₁ hκ
    (show 0 < 1/((p:ℝ)+1) by positivity))
  have hGpath := hg.quasiMeasurePreserving.ae (ae_gaussianSignedDegreeRow_regularProcess hσ)
  filter_upwards [hP,hcountG,hcountP,hD,hbad,hc,hGpath] with ω hPol hGcap hPcap hDω hbadω hcω hpath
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

theorem ae_kacReciprocal_mainWindow_count_comparison_of_C1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hpre : ∀ᵐ ω ∂μ, ∃ A≥0, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1, ∀ σ : ℝ, |σ|=1 →
      |∑ i∈Finset.range k,signedKacCoefficients σ (reverseKacCoefficients n (ξ ω)) i| ≤
        A*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1))
    (hξ : ∀ᵐ ω ∂μ, ∃ j, ξ ω j≠0)
    {β : ℝ} (hβ₀ : (3:ℝ)/4 < β) (hβ₁ : β < 1)
    {κ : ℝ} (hκ : (3:ℝ)/4 < κ)
    (hc : ∀ᵐ ω ∂μ, KacReciprocalMainC1Approximation β κ (ξ ω) (g ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (kacReciprocalMainCount (ξ ω) n (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n):ℝ) /
        Real.log (n:ℝ) -
      (gaussianDegreeExteriorZeroCount n (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n) (g ω):ℝ) /
        Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hP {σ : ℝ} (hσ : σ≠0) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))) n≠0 := by
    filter_upwards [hξ] with ω ⟨j,hj⟩
    exact (eventually_ge_atTop j).mono (fun _ h => kacPolynomial_signedReverse_ne_zero h hj hσ)
  have hpos := ae_kacReciprocal_signed_mainWindow_count_comparison_of_C1 ξ g hg hpre
    (show |(1:ℝ)|=1 by norm_num) hβ₁ hκ hc (hP (by norm_num : (1:ℝ)≠0))
  have hneg := ae_kacReciprocal_signed_mainWindow_count_comparison_of_C1 ξ g hg hpre
    (show |(-1:ℝ)|=1 by norm_num) hβ₁ hκ hc (hP (by norm_num : (-1:ℝ)≠0))
  have hposPath := hg.quasiMeasurePreserving.ae
    (ae_gaussianSignedDegreeRow_regularProcess (show |(1:ℝ)|=1 by norm_num))
  have hnegPath := hg.quasiMeasurePreserving.ae
    (ae_gaussianSignedDegreeRow_regularProcess (show |(-1:ℝ)|=1 by norm_num))
  filter_upwards [hξ,hpos,hneg,hposPath,hnegPath] with ω ⟨j,hj⟩ hω₁ hω₂ hp hn
  let a := kacMainWindowStart β
  let b := gaussianFiniteCoreEndpoint
  have hGauss (n : ℕ) (ha : 0 < a n) :
      gaussianDegreeExteriorZeroCount n (a n) (b n) (g ω) =
        gaussianIntervalZeroCount (a n) (b n) (gaussianSignedDegreeRow 1 n (g ω)) +
        gaussianIntervalZeroCount (a n) (b n) (gaussianSignedDegreeRow (-1) n (g ω)) := by
    have hp' (t : ℝ) : gaussianRegularProcess t (gaussianSignedDegreeRow 1 n (g ω)) =
        gaussianDegreeProcess (n:ℤ) t (g ω) := by simpa only [one_mul] using hp n t
    have hn' (t : ℝ) : gaussianRegularProcess t (gaussianSignedDegreeRow (-1) n (g ω)) =
        gaussianDegreeProcess (n:ℤ) (-t) (g ω) := by simpa only [neg_one_mul] using hn n t
    have hfinP := gaussianIntervalZeroCount_finite (a n) (b n) (gaussianSignedDegreeRow 1 n (g ω))
    have hfinN := gaussianIntervalZeroCount_finite (a n) (b n) (gaussianSignedDegreeRow (-1) n (g ω))
    simp only [hp'] at hfinP
    simp only [hn'] at hfinN
    simpa only [gaussianDegreeExteriorZeroCount,gaussianIntervalZeroCount,hp',hn'] using
      ncard_zeroSet_two_signed_intervals ha hfinP hfinN
  have hadd := hω₁.add hω₂
  rw [zero_add] at hadd
  apply hadd.congr'
  filter_upwards [eventually_ge_atTop j,
    (tendsto_kacMainWindowStart_atTop (by linarith only [hβ₀])).eventually (eventually_gt_atTop 0)]
    with n hnj han
  change _ = (kacReciprocalMainCount (ξ ω) n (a n) (b n):ℝ)/Real.log (n:ℝ) -
    (gaussianDegreeExteriorZeroCount n (a n) (b n) (g ω):ℝ)/Real.log (n:ℝ)
  rw [kacReciprocalMainCount_eq_signed_counts hnj hj han,hGauss n han]
  simp only [Nat.cast_add]
  ring

end KacLimitSet2611
