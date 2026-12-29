import KacLimitSet2611.GaussianPowerBlockCoupling
import KacLimitSet2611.GaussianInnerWindow
import KacLimitSet2611.PressureCritical

/-! Infinitely many successful independent blocks yield the lower
inequality of the actual common-coefficient Gaussian limsup theorem. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem ae_gaussianDegreeCentral_frequently_ge_of_power_blocks
    {b : ℕ → ℝ} (hb : Tendsto (fun n => b n/Real.log (n:ℝ)) atTop (𝓝 (1/2)))
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m) {c a s η δ ε : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (htilt : deriv kacPressure s=a)
    (hJ : a*s-kacPressure s < 1) (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+a/m)+δ ≤ ε/8) (hεp : 3*ε*(p:ℝ) ≤ 1)
    (hc : 0 ≤ c) (hgeometry : c*((p:ℝ)+1) < (a-η)*(p:ℝ)) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∃ᶠ n : ℕ in atTop,
      c ≤ (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω:ℝ)/Real.log (n:ℝ) := by
  let Z (n : ℕ) (ω : ℤ → ℝ) := (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω:ℝ)/Real.log (n:ℝ)
  let E := gaussianPowerBlockAuxSuccess p m a η
  let B := gaussianPowerBlockMismatch p
  have he := ae_frequently_mem_of_independent_divergence (measurableSet_gaussianPowerBlockAuxSuccess p m a η)
    (iIndepSet_gaussianPowerBlockAuxSuccess p m a η)
    (tsum_gaussianPowerBlockAuxSuccess_eq_top hp hm ha hs htilt hJ hη hδ hε hslack hεp)
  have hbad := ae_eventually_notMem_of_summable_measureReal (summable_gaussianPowerBlockMismatch hp)
  have hwin := eventually_gaussianPowerBlockWindow_le_outer p hb
  have hlev := eventually_gaussianPowerBlockWindow_level hp hc hgeometry
  have hLift : ∀ᵐ ω ∂gaussianBlockMeasure, ∃ᶠ n : ℕ in atTop, c ≤ Z n (gaussianBlockOriginal ω) := by
    filter_upwards [he,hbad] with ω hω hω'
    apply frequently_ge_of_frequent_block (x := fun n => Z n (gaussianBlockOriginal ω))
      (tendsto_gaussianPowerBlockStart_atTop p) (hω.and_eventually (hω'.and (hwin.and hlev)))
    intro j hj
    let L := gaussianBlockWindow (gaussianPowerBlockSize p j)
    have hSub : gaussianPowerBlockCoefficients p j ω∈gaussianPowerBlockSuccess p m a η j := hj.1
    obtain ⟨i,hi⟩ := mem_iUnion.mp hSub
    let n := gaussianPowerBlockCandidate p j i
    have hno : ω∉ B j := hj.2.1
    have hW : L/2 ≤ b n := hj.2.2.1 i
    have hLvl : c*Real.log (n:ℝ) ≤ (a-η)*L := hj.2.2.2 i
    have hN : gaussianDegreeCenteredZeroCount (n:ℤ) L (gaussianBlockOriginal ω) =
        gaussianDegreeCenteredZeroCount (n:ℤ) L (gaussianPowerBlockCoefficients p j ω) := by
      by_contra hne
      exact hno (mem_iUnion.mpr ⟨i,hne⟩)
    refine ⟨n,gaussianPowerBlockStart_le_candidate p j i,?_⟩
    apply (le_div_iff₀ (gaussianPowerBlockCandidate_log_pos p j i)).mpr
    calc
      _ ≤ (a-η)*L := hLvl
      _ ≤ gaussianDegreeCenteredZeroCount (n:ℤ) L (gaussianPowerBlockCoefficients p j ω) :=
        centeredCountProfile_full_lower hm hi
      _ = gaussianDegreeCenteredZeroCount (n:ℤ) L (gaussianBlockOriginal ω) := hN.symm
      _ ≤ _ := by
        change (gaussianIntervalZeroCount (-(L/2)) (L/2)
          (gaussianBackwardCoefficients n (gaussianBlockOriginal ω)):ℝ) ≤
            (gaussianIntervalZeroCount (-b n) (b n) (gaussianBackwardCoefficients n
              (gaussianBlockOriginal ω)):ℝ)
        exact_mod_cast gaussianIntervalZeroCount_mono (neg_le_neg hW) hW _
  let A (n : ℕ) := {ω | c≤Z n ω}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const
    (((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
      (measurable_gaussianDegreeIntervalZeroCount n (-b n) (b n))).div_const _)
  have hmeas : MeasurableSet {ω | ∃ᶠ n in atTop, c≤Z n ω} := by
    have hh : {ω | ∃ᶠ n in atTop, c≤Z n ω} = limsup A atTop := by
      ext ω
      change (∃ᶠ n : ℕ in atTop, ω∈A n) ↔ ω∈limsup A atTop
      exact mem_limsup_iff_frequently_mem.symm
    rw [hh]
    exact MeasurableSet.measurableSet_limsup hA
  have h := (ae_map_iff gaussianBlockOriginal_preserving.measurable.aemeasurable hmeas).mpr hLift
  rwa [gaussianBlockOriginal_preserving.map_eq] at h

theorem ae_gaussianDegreeCentral_frequently_ge_of_subcritical
    {b : ℕ → ℝ} (hb : Tendsto (fun n => b n/Real.log (n:ℝ)) atTop (𝓝 (1/2)))
    {c a : ℝ} (hc : 0 < c) (hca : c < a) (ha : 1/Real.pi < a) (ha' : a < kacCriticalLevel) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∃ᶠ n : ℕ in atTop,
      c ≤ (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω:ℝ)/Real.log (n:ℝ) := by
  obtain ⟨s,⟨hs,hs'⟩,_⟩ := existsUnique_positive_tilt ha
  have ha₀ : 0 ≤ a := (div_nonneg zero_le_one Real.pi_pos.le).trans ha.le
  have hJ := kacUpperRate_lt_one_of_lt_critical ha'
  rw [kacUpperRate_eq_tilt hs.le hs'] at hJ
  have hJ' := ENNReal.ofReal_lt_one.mp hJ
  obtain ⟨p,hp⟩ := exists_nat_gt (c/(a-c))
  have hp' : 0 < (p:ℝ) := (div_pos hc (sub_pos.mpr hca)).trans hp
  have hpn : 0 < p := Nat.cast_pos.mp hp'
  have hG : c*((p:ℝ)+1) < a*(p:ℝ) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hca)).mp hp
    linarith
  let g := a*(p:ℝ)-c*((p:ℝ)+1)
  have hg : 0 < g := sub_pos.mpr hG
  let ε := 1/(6*(p:ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let δ := ε/32
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let η := min (g/(2*(p:ℝ))) (ε/(32*(s+1)))
  have hη : 0 < η := lt_min (div_pos hg (by positivity)) (div_pos hε (by positivity))
  have hηp : η*(p:ℝ) ≤ g/2 := by
    have h := mul_le_mul_of_nonneg_right (show η ≤ g/(2*(p:ℝ)) from min_le_left _ _) hp'.le
    have he : g/(2*(p:ℝ))*(p:ℝ)=g/2 := by field_simp [hp'.ne']
    rwa [he] at h
  have hgeo : c*((p:ℝ)+1) < (a-η)*(p:ℝ) := by
    dsimp only [g] at hηp hg
    linarith only [hηp,hg]
  obtain ⟨m,hm⟩ := exists_nat_gt (a/η)
  have hm' : 0 < (m:ℝ) := (div_nonneg ha₀ hη.le).trans_lt hm
  have hme : a/m ≤ η := by
    have he := (div_lt_iff₀ hη).mp hm
    exact (div_le_iff₀ hm').mpr (by linarith)
  have hslack : s*(η+a/m)+δ ≤ ε/8 := by
    have hηs : η*(32*(s+1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right (g/(2*(p:ℝ))) _)
    have h := mul_le_mul_of_nonneg_left hme hs.le
    dsimp only [δ]
    linarith only [hηs,h,hη.le,hε.le]
  have hep : 3*ε*(p:ℝ) ≤ 1 := by
    dsimp only [ε]
    have he : 3*(1/(6*(p:ℝ)))*(p:ℝ)=(1/2:ℝ) := by field_simp [hp'.ne']; ring
    rw [he]
    norm_num
  exact ae_gaussianDegreeCentral_frequently_ge_of_power_blocks hb hpn (Nat.cast_pos.mp hm') ha₀ hs hs'
    hJ' hη hδ hε hslack hep hc.le hgeo

theorem ae_gaussianDegreeExterior_frequently_ge_of_lt_critical
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < b n)
    (ha : Tendsto (fun n => a n/Real.log (n:ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun n => b n/Real.log (n:ℝ)) atTop (𝓝 (1/2)))
    {c : ℝ} (hc : 0 < c) (hcrit : c < kacCriticalLevel) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∃ᶠ n : ℕ in atTop,
      c ≤ (gaussianDegreeExteriorZeroCount n (a n) (b n) ω:ℝ)/Real.log (n:ℝ) := by
  let d := (c+kacCriticalLevel)/2
  let a' := (max (1/Real.pi) d+kacCriticalLevel)/2
  have hd : c < d := by dsimp only [d]; linarith
  have hdC : d < kacCriticalLevel := by dsimp only [d]; linarith
  have hA : max (1/Real.pi) d < a' := by
    dsimp only [a']
    linarith only [max_lt kacCriticalLevel_gt hdC]
  have hAc : a' < kacCriticalLevel := by dsimp only [a']; linarith only [max_lt kacCriticalLevel_gt hdC]
  have hL := ae_gaussianDegreeCentral_frequently_ge_of_subcritical hb (hc.trans hd)
    ((le_max_right _ _).trans_lt hA) ((le_max_left _ _).trans_lt hA) hAc
  have hi := ae_gaussianDegreeInner_count_div_log_tendsto_zero ha
  filter_upwards [hL,hi] with ω hω hI
  have hε : 0 < d-c := sub_pos.mpr hd
  have hsmall := (tendsto_order.mp hI).2 (d-c) hε
  have h := hω.and_eventually (hsmall.and (hab.and (eventually_ge_atTop 2)))
  apply h.mono
  intro n hn
  obtain ⟨hN,hs,hwin,hn⟩ := hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hh := gaussianDegreeIntervalZeroCount_le_exterior_add_inner n hwin.1 hwin.2.le ω
  have hcount := div_le_div_of_nonneg_right (show
    (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω:ℝ)≤
      (gaussianDegreeExteriorZeroCount n (a n) (b n) ω:ℝ)+
        (gaussianDegreeIntervalZeroCount n (-a n) (a n) ω:ℝ) by exact_mod_cast hh) hlog.le
  rw [add_div] at hcount
  linarith only [hN,hs,hcount]

theorem gaussianDegreeExterior_ae_limsup_eq_critical (a b : ℕ → ℝ)
    (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < b n)
    (ha : Tendsto (fun n => a n/Real.log (n:ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun n => b n/Real.log (n:ℝ)) atTop (𝓝 (1/2))) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      limsup (fun n : ℕ => (gaussianDegreeExteriorZeroCount n (a n) (b n) ω:ℝ)/Real.log (n:ℝ))
        atTop = kacCriticalLevel := by
  let X (n : ℕ) (ω : ℤ → ℝ) := (gaussianDegreeExteriorZeroCount n (a n) (b n) ω:ℝ)/Real.log (n:ℝ)
  have hb₂ : Tendsto (fun n => 2*b n/Real.log (n:ℝ)) atTop (𝓝 1) := by
    have h := hb.const_mul 2
    norm_num at h
    simpa only [←mul_div_assoc] using h
  let C := kacPressure 1+3
  have hbounded : ∀ᵐ ω ∂gaussianBilateralMeasure, IsBoundedUnder (· ≤ ·) atTop (fun n => X n ω) := by
    have hac := (tendsto_order.mp (tendsto_gaussianZeroCount_cgf_positive 1 zero_le_one)).2
      (kacPressure 1+(1/2)) (by linarith)
    have hcgf := eventually_gaussianDegreeInterval_cgf_log_bound_of_pressure hb₂ 1 (1/2) (by norm_num) hac
    have hI := hab.mono (fun n hn => integrable_exp_gaussianDegreeIntervalZeroCount n
      (show -b n < b n by linarith [hn.1,hn.2]) 1)
    have h := ae_eventually_lt_of_cgf_log_bound (C := 0) zero_le_one
      (show 1 < C*1-(kacPressure 1+2*(1/2)) by dsimp only [C]; linarith) hI
      (by simpa only [add_zero] using hcgf)
    filter_upwards [h] with ω hω
    refine ⟨C,?_⟩
    change ∀ᶠ n : ℕ in atTop, X n ω ≤ C
    filter_upwards [hω,hab,eventually_ge_atTop (1:ℕ)] with n hn hwin hn'
    have he := gaussianDegreeExteriorZeroCount_le_interval n hwin.1 hwin.2.le ω
    exact (div_le_div_of_nonneg_right (by exact_mod_cast he)
      (Real.log_nonneg (by exact_mod_cast hn'))).trans hn.le
  let c (k : ℕ) := kacCriticalLevel-kacCriticalLevel/((k:ℝ)+2)
  have hC : 0 < kacCriticalLevel := (div_pos zero_lt_one Real.pi_pos).trans kacCriticalLevel_gt
  have hc (k : ℕ) : 0 < c k := by
    unfold c
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+2)).mpr
    nlinarith [mul_nonneg hC.le (Nat.cast_nonneg k)]
  have hc' (k : ℕ) : c k < kacCriticalLevel := sub_lt_self _ (by positivity)
  have ht : Tendsto c atTop (𝓝 kacCriticalLevel) := by
    have hd : Tendsto (fun k : ℕ => (k:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    simpa only [c,sub_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd))
  have hlo := ae_limsup_ge_of_countable_blocks ht hbounded
    (fun k => ae_gaussianDegreeExterior_frequently_ge_of_lt_critical a b hab ha hb (hc k) (hc' k))
  filter_upwards [gaussianDegreeExterior_ae_limsup_le_critical a b hab hb,hlo] with ω h₁ h₂
  exact le_antisymm h₁ h₂

/-- The bilateral series in Theorem 2.1, counted with distinct real zeros. -/
theorem gaussianBilateralSeriesExterior_ae_limsup_eq_critical (a b : ℕ → ℝ)
    (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < b n)
    (ha : Tendsto (fun n => a n/Real.log (n:ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun n => b n/Real.log (n:ℝ)) atTop (𝓝 (1/2))) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      limsup (fun n : ℕ =>
        ({t | t ∈ Icc (-b n) (-a n) ∪ Icc (a n) (b n) ∧
          (Real.cosh t)⁻¹*gaussianPowerSeries (gaussianBackwardCoefficients n ω) (Real.tanh t)=0}.ncard:ℝ)/
        Real.log (n:ℝ)) atTop = kacCriticalLevel := by
  filter_upwards [gaussianDegreeProcess_eq_series_ae,
    gaussianDegreeExterior_ae_limsup_eq_critical a b hab ha hb] with ω hseries h
  simpa only [gaussianDegreeExteriorZeroCount,hseries] using h

end KacLimitSet2611
