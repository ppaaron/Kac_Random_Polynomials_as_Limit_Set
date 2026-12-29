import KacLimitSet2611.GaussianProfileRestart
import KacLimitSet2611.GaussianBlockScales
import KacLimitSet2611.BlockSuccessPowerBound

/-! The stationary profile probability and the lagged restart estimate
give a power lower bound for a success somewhere among consecutive degrees. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem eventually_gaussianDegreeProfile_block_estimates
    {m : ℕ} (hm : 0 < m) {a s η δ ε : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (htilt : deriv kacPressure s=a) (hJ' : a*s-kacPressure s < 1)
    (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+a/m)+δ ≤ ε/8) :
    ∀ᶠ K : ℕ in atTop,
      let x := Real.log (K:ℝ)
      let J := a*s-kacPressure s
      let E (n : ℤ) := centeredCountProfileEvent (gaussianDegreeCenteredZeroCount n) m
        (gaussianBlockWindow K) a η
      1 ≤ K ∧
      (∀ n : ℤ, Real.exp ((-J-ε)*x) ≤ gaussianBilateralMeasure.real (E n) ∧
        gaussianBilateralMeasure.real (E n) ≤ Real.exp ((-J+ε/4)*x)) ∧
      (∀ (n : ℤ) (h : ℕ), 0 < h → h < K →
        gaussianBilateralMeasure.real (E n ∩ E (n+(h:ℤ))) ≤
          Real.exp ((-J+ε)*x-J*Real.log (h:ℝ))) := by
  let J := a*s-kacPressure s
  have hJ : 0 < J := positive_tilt_rate hs htilt
  have hsmall : s*η+δ ≤ ε/8 := by
    have h := mul_nonneg hs.le (div_nonneg ha (Nat.cast_nonneg m))
    linarith only [hslack,h]
  obtain ⟨C,hC,hrestart⟩ := exists_gaussianDegreeProfile_joint_restart_bound
  obtain ⟨L₀,htail⟩ := eventually_atTop.mp (eventually_gaussianZeroCount_tail_pressure_le hs.le hδ)
  have hmarg₁ := tendsto_gaussianBlockWindow_atTop.eventually
    (eventually_gaussianCenteredProfile_measure_lower hm hs htilt hη hδ)
  have hmarg₂ := tendsto_gaussianBlockWindow_atTop.eventually
    (eventually_gaussianCenteredProfile_measure_upper (a := a) (η := η) hm hs.le hδ)
  have hβ : 0 < ε/(8*J) := div_pos hε (by positivity)
  have h₂ : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_gaussianBlockWindow_atTop.eventually
      (eventually_gt_atTop (0:ℝ)),hmarg₁,hmarg₂,
    eventually_gaussianBlockMargin_le_mul hβ,tendsto_gaussianBlockMargin_atTop.eventually (eventually_ge_atTop L₀),
    eventually_gaussianBlock_restart_error_le_power C hC 3,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (Real.log 2/(ε/2)))]
    with K hK hL hl hu hw hw₀ herror htwo
  dsimp only
  let x := Real.log (K:ℝ)
  let w := gaussianBlockMargin K
  let L := gaussianBlockWindow K
  let E (n : ℤ) := centeredCountProfileEvent (gaussianDegreeCenteredZeroCount n) m L a η
  change 1 ≤ K ∧
      (∀ n : ℤ, Real.exp ((-J-ε)*x) ≤ gaussianBilateralMeasure.real (E n) ∧
        gaussianBilateralMeasure.real (E n) ≤ Real.exp ((-J+ε/4)*x)) ∧
      (∀ (n : ℤ) (h : ℕ), 0 < h → h < K →
        gaussianBilateralMeasure.real (E n ∩ E (n+(h:ℤ))) ≤
          Real.exp ((-J+ε)*x-J*Real.log (h:ℝ)))
  have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg _
  have he : L=x-w := rfl
  have hLx : L ≤ x := by linarith only [he,hw_nonneg]
  have hx : 0 < x := hL.trans_le hLx
  have hJw : J*w ≤ (ε/8)*x := by
    have h := mul_le_mul_of_nonneg_left hw hJ.le
    change J*w ≤ J*(ε/(8*J)*x) at h
    rw [←mul_assoc,show J*(ε/(8*J))=ε/8 by field_simp [hJ.ne']] at h
    exact h
  have hLo (n : ℤ) : Real.exp ((-J-ε)*x) ≤ gaussianBilateralMeasure.real (E n) := by
    have hbound : (J+s*η+δ)*L ≤ (J+ε)*x := by
      calc
        _ ≤ (J+ε)*L := mul_le_mul_of_nonneg_right (by linarith only [hsmall,hε]) hL.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hLx (by positivity)
    rw [gaussianDegreeCenteredProfile_measure]
    exact (Real.exp_le_exp.mpr (by linarith only [hbound])).trans hl
  have hHi (n : ℤ) : gaussianBilateralMeasure.real (E n) ≤ Real.exp ((-J+ε/4)*x) := by
    have hbound : (s*η+δ)*L ≤ (ε/8)*x :=
      (mul_le_mul_of_nonneg_right hsmall hL.le).trans (mul_le_mul_of_nonneg_left hLx (by positivity))
    rw [gaussianDegreeCenteredProfile_measure]
    apply hu.trans
    apply Real.exp_le_exp.mpr
    change (-J+s*η+δ)*L ≤ _
    rw [he] at ⊢
    have hbound' : (s*η+δ)*(x-w) ≤ (ε/8)*x := he ▸ hbound
    linarith only [hJw,hbound']
  refine ⟨hK,fun n => ⟨hLo n,hHi n⟩,?_⟩
  intro n h hh hhK
  let t := Real.log (h:ℝ)
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have htx : t ≤ x := Real.log_le_log hh' (Nat.cast_le.mpr hhK.le)
  by_cases hshort : t < 2*w
  · have hb : J*t ≤ (ε/4)*x := by
      have h := mul_le_mul_of_nonneg_left hshort.le hJ.le
      linarith only [h,hJw]
    calc
      _ ≤ gaussianBilateralMeasure.real (E n) := measureReal_mono Set.inter_subset_left
      _ ≤ Real.exp ((-J+ε/4)*x) := hHi n
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hb,mul_nonneg hε.le hx.le])
  · let τ := t-w
    have hlong : 2*w ≤ t := le_of_not_gt hshort
    have hwτ : w ≤ τ := by dsimp only [τ]; linarith only [hlong]
    have hwpos : 0 < w := Real.sqrt_pos.mpr hx
    have hτ : 0 < τ := hwpos.trans_le hwτ
    have hτL : τ ≤ L := by dsimp only [τ]; linarith only [htx,he]
    have hτx : τ ≤ x := hτL.trans hLx
    let b := a*τ-(η+a/m)*L
    have htBound : gaussianCoefficientMeasure.real {ω | b ≤ gaussianZeroCount τ ω} ≤
        Real.exp (-J*t+(ε/4)*x) := by
      have hbudget : s*(η+a/m)*L+δ*τ ≤ (ε/8)*x := by
        have hne : 0 ≤ s*(η+a/m) :=
          mul_nonneg hs.le (add_nonneg hη.le (div_nonneg ha (Nat.cast_nonneg m)))
        have hb₁ := mul_le_mul_of_nonneg_left hLx hne
        have hb₂ := mul_le_mul_of_nonneg_left hτx hδ.le
        have hb₃ := mul_le_mul_of_nonneg_right hslack hx.le
        linarith only [hb₁,hb₂,hb₃]
      apply (htail τ (hw₀.trans hwτ) b).trans
      apply Real.exp_le_exp.mpr
      calc
        _ = -J*t+J*w+(s*(η+a/m)*L+δ*τ) := by
          dsimp only [b,τ,J]
          ring
        _ ≤ _ := by linarith only [hJw,hbudget]
    have hr := hrestart n h w L a η m hh hm ha (sub_pos.mp hτ) hτL
    dsimp only at hr
    change gaussianBilateralMeasure.real (E n ∩ E (n+(h:ℤ))) ≤
      gaussianBilateralMeasure.real (E n)*gaussianCoefficientMeasure.real {ω | b ≤ gaussianZeroCount τ ω}+
        C*(1+τ^2)*Real.exp (-(Real.exp w)/3) at hr
    have hprod : gaussianBilateralMeasure.real (E n)*gaussianCoefficientMeasure.real {ω | b ≤ gaussianZeroCount τ ω} ≤
        Real.exp ((-J+ε/2)*x-J*t) := by
      calc
        _ ≤ Real.exp ((-J+ε/4)*x)*Real.exp (-J*t+(ε/4)*x) :=
          mul_le_mul (hHi n) htBound measureReal_nonneg (Real.exp_pos _).le
        _ = _ := by rw [←Real.exp_add]; congr 1; ring
    have hErr : C*(1+τ^2)*Real.exp (-(Real.exp w)/3) ≤ Real.exp ((-J+ε/2)*x-J*t) := by
      have hsq := pow_le_pow_left₀ hτ.le hτx 2
      have hm : C*(1+τ^2) ≤ C*(1+x^2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hC
      have hEt := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-(Real.exp w)/3)).le
      have htJ := mul_le_mul_of_nonneg_left htx hJ.le
      have hJx := mul_le_mul_of_nonneg_right hJ'.le hx.le
      have hfinal : -3*x ≤ (-J+ε/2)*x-J*t := by
        linarith only [htJ,hJx,mul_nonneg h₂.le hx.le,hx.le]
      exact hEt.trans (herror.trans (Real.exp_le_exp.mpr hfinal))
    apply hr.trans
    apply (add_le_add hprod hErr).trans
    calc
      _ = Real.exp (Real.log 2)*Real.exp ((-J+ε/2)*x-J*t) := by
        rw [Real.exp_log (by norm_num : 0 < (2:ℝ)),two_mul]
      _ ≤ _ := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := (div_le_iff₀ h₂).mp htwo
        change Real.log 2 ≤ x*(ε/2) at h
        change Real.log 2+((-J+ε/2)*x-J*t) ≤ (-J+ε)*x-J*t
        linarith only [h]

theorem eventually_gaussianDegreeBlock_success_lower
    {m : ℕ} (hm : 0 < m) {a s η δ ε : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (htilt : deriv kacPressure s=a) (hJ' : a*s-kacPressure s < 1)
    (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+a/m)+δ ≤ ε/8) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℤ,
      let J := a*s-kacPressure s
      (K:ℝ)^(-(3*ε))/(1+2*(1+(1-J)⁻¹)) ≤
        gaussianBilateralMeasure.real (⋃ i : Fin K,
          centeredCountProfileEvent (gaussianDegreeCenteredZeroCount (n+(i.val:ℤ))) m
            (gaussianBlockWindow K) a η) := by
  filter_upwards [eventually_gaussianDegreeProfile_block_estimates hm ha hs htilt hJ' hη hδ hε hslack]
    with K hK n
  dsimp only at hK ⊢
  let J := a*s-kacPressure s
  let x : ℝ := Real.log (K:ℝ)
  let E (p : ℤ) := centeredCountProfileEvent (gaussianDegreeCenteredZeroCount p) m (gaussianBlockWindow K) a η
  obtain ⟨hK,hmarg,hjoint⟩ := hK
  have hKp : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast hK)
  apply finite_block_success_pow_lower hK (fun i => E (n+(i.val:ℤ)))
    (fun i => measurableSet_centeredCountProfileEvent (measurable_gaussianDegreeCenteredZeroCount _) _ _ _ _)
      (positive_tilt_rate hs htilt).le hJ'
  · intro i
    rw [Real.rpow_def_of_pos hKp,mul_comm]
    exact (hmarg _).1
  · intro i
    rw [Real.rpow_def_of_pos hKp,mul_comm]
    apply (hmarg _).2.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) hx
  · intro i j hij
    let h := j.val-i.val
    have hi : i.val < j.val := hij
    have hh : 0 < h := Nat.sub_pos_of_lt hi
    have hhK : h < K := (Nat.sub_le _ _).trans_lt j.isLt
    have he : (n+(i.val:ℤ))+(h:ℤ)=n+(j.val:ℤ) := by dsimp only [h]; omega
    have hb := hjoint (n+(i.val:ℤ)) h hh hhK
    rw [he] at hb
    apply hb.trans_eq
    rw [Real.rpow_def_of_pos hKp,Real.rpow_def_of_pos (Nat.cast_pos.mpr hh),←Real.exp_add]
    congr 1
    dsimp only [x,h,J]
    ring

end KacLimitSet2611
