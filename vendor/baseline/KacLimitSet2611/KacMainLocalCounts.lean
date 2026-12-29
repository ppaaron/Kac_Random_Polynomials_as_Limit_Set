import KacLimitSet2611.KacArrayShortCellCount

/-! The local distinct-root count bound applies to every short cell of
the actual main window of a logarithmically coupled reciprocal row. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem eventually_mainComparison_error_le_halfPow_threshold {κ : ℝ} (hκ : (3/4:ℝ)<κ) :
    ∀ᶠ n : ℕ in atTop,
      2*Real.exp (-kacMainWindowStart κ n) ≤ (1/2:ℝ)^gaussianMainCellRootThreshold n := by
  have hsub : 0<κ-3/4 := sub_pos.mpr hκ
  have ht := (tendsto_rpow_atTop hsub).comp tendsto_log_natCast_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (4:ℝ)),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (2:ℕ)] with n hn hL hn₂
  let T := Real.log (n:ℝ)
  let l := Real.log ((n:ℝ)+1)
  let h := gaussianMainCellRootThreshold n
  have hT : 0<T := zero_lt_one.trans_le hL
  have hl : 0≤l := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hl₂ : l≤2*T := by
    have hN : (2:ℝ)≤n := by exact_mod_cast hn₂
    have hN' : (n:ℝ)+1≤(n:ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg (α := ℝ) n),hN]
    simpa only [T,l,Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hN'
  have hrl : l^(3/4:ℝ)≤2*T^(3/4:ℝ) := by
    calc
      _ ≤ (2*T)^(3/4:ℝ) := Real.rpow_le_rpow hl hl₂ (by norm_num)
      _ = (2:ℝ)^(3/4:ℝ)*T^(3/4:ℝ) := Real.mul_rpow (by norm_num) hT.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
          (by norm_num : (3/4:ℝ)≤1)
        simpa only [Real.rpow_one] using h) (Real.rpow_nonneg hT.le _)
  have hceil : (h:ℝ)<l^(3/4:ℝ)+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hl _)
  have hr : 1≤T^(3/4:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hκ' : (h:ℝ)+1≤kacMainWindowStart κ n := by
    have hpow : 4*T^(3/4:ℝ)≤T^κ := by
      have he := mul_le_mul_of_nonneg_right (show 4≤T^(κ-3/4) from hn) (Real.rpow_nonneg hT.le (3/4:ℝ))
      rw [←Real.rpow_add hT,sub_add_cancel] at he
      exact he
    change (h:ℝ)+1≤T^κ
    linarith only [hpow,hrl,hceil,hr]
  have hlog₂ : Real.log (2:ℝ)≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    linarith
  have h₁ : Real.log (2:ℝ) - kacMainWindowStart κ n ≤ -((h:ℝ)*Real.log 2) := by
    have h := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg (α := ℝ) h)
    linarith only [hlog₂,h,hκ']
  calc
    _ = Real.exp (Real.log (2:ℝ)-kacMainWindowStart κ n) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num)]
    _ ≤ Real.exp (-((h:ℝ)*Real.log 2)) := Real.exp_le_exp.mpr h₁
    _ = _ := by rw [Real.exp_neg,Real.exp_nat_mul (n:=h),Real.exp_log (by norm_num),one_div,inv_pow]

private theorem kacSechSeries_signed_eq_degreeArgument (G : ℕ → ℝ) {σ : ℝ} (hσ : |σ|=1) (t : ℝ) :
    kacSechPowerSeries (signedKacCoefficients σ G) t = kacSechPowerSeries G (σ*t) := by
  rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hσ with rfl | rfl
  · simp only [one_mul,kacSechPowerSeries,gaussianPowerSeries,signedKacCoefficients,one_pow]
  · simp only [kacSechPowerSeries,neg_one_mul,Real.cosh_neg,Real.tanh_neg,gaussianPowerSeries]
    congr 1
    apply tsum_congr
    intro j
    rw [signedKacCoefficients,neg_pow]
    ring

def gaussianSignedDegreeRow (σ : ℝ) (n : ℕ) (ω : ℤ → ℝ) : ℕ → ℝ :=
  signedKacCoefficients σ (gaussianBackwardCoefficients (n:ℤ) ω)

theorem gaussianSignedDegreeRow_measurePreserving {σ : ℝ} (hσ : |σ|=1) (n : ℕ) :
    MeasurePreserving (gaussianSignedDegreeRow σ n) gaussianBilateralMeasure gaussianCoefficientMeasure := by
  have hB : MeasurePreserving (gaussianBackwardCoefficients (n:ℤ)) gaussianBilateralMeasure
      gaussianCoefficientMeasure := ⟨measurable_gaussianBackwardCoefficients _,gaussianBackwardCoefficients_map _⟩
  rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hσ with h | h
  · have he : gaussianSignedDegreeRow σ n=gaussianBackwardCoefficients (n:ℤ) := by
      funext ω j
      simp only [gaussianSignedDegreeRow,h,signedKacCoefficients,one_pow,one_mul]
    rwa [he]
  · exact (show MeasurePreserving (fun η : ℕ → ℝ => signedKacCoefficients σ η)
      gaussianCoefficientMeasure gaussianCoefficientMeasure by
        rw [h]
        exact alternatingKacCoefficients_preserving).comp hB

theorem ae_gaussianSignedDegreeRow_regularProcess {σ : ℝ} (hσ : |σ|=1) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ n : ℕ, ∀ t : ℝ,
      gaussianRegularProcess t (gaussianSignedDegreeRow σ n ω)=gaussianDegreeProcess (n:ℤ) (σ*t) ω := by
  have H := ae_all_iff.mpr (fun n : ℕ => (gaussianSignedDegreeRow_measurePreserving hσ n).quasiMeasurePreserving.ae
    gaussianRegularProcess_powerSeries_ae)
  filter_upwards [H,gaussianDegreeProcess_eq_series_ae] with ω hω hs
  intro n t
  rw [hω n t,hs (n:ℤ) (σ*t)]
  exact kacSechSeries_signed_eq_degreeArgument (gaussianBackwardCoefficients (n:ℤ) ω) hσ t

theorem ae_kacReciprocal_signed_shortCell_zeroCounts_lt_threshold
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    {β : ℝ} (hβ : (3/4:ℝ)<β) (hβ₁ : β≤1) {σ : ℝ} (hσ : |σ|=1)
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, M n≤n+1)
    (a b : (n : ℕ) → Fin (M n) → ℝ) {L : ℝ} (hL : 0<L)
    (hgeom : ∀ᶠ n : ℕ in atTop, ∀ j,
      kacMainWindowStart β n≤a n j ∧ b n j≤gaussianFiniteCoreEndpoint n ∧
        L≤b n j-a n j ∧ b n j-a n j≤1/8) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n),
      realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))) n)
        (Icc (Real.tanh (a n j)) (Real.tanh (b n j))) < gaussianMainCellRootThreshold n := by
  let G (n : ℕ) (ω : Ω) := gaussianSignedDegreeRow σ n (g ω)
  let X (n : ℕ) (ω : Ω) := signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))
  have hG (n : ℕ) : MeasurePreserving (G n) μ gaussianCoefficientMeasure :=
    (gaussianSignedDegreeRow_measurePreserving hσ n).comp hg
  have hGpath := hg.quasiMeasurePreserving.ae (ae_gaussianSignedDegreeRow_regularProcess hσ)
  have hpre : ∀ᵐ ω ∂μ, ∃ A≥0, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1,
      |∑ i ∈ Finset.range k, X n ω i|≤A*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1) := by
    filter_upwards [ae_reversedKac_signed_squareRoot_prefix_bound_of_logarithmic_coupling ξ g hg hc]
      with ω ⟨A,hA,h⟩
    exact ⟨A,hA,h.mono (fun _ hn k hk => hn k hk σ hσ)⟩
  let κ := (β+3/4)/2
  have hκ : (3/4:ℝ)<κ := by unfold κ; linarith only [hβ]
  have hκβ : κ<β := by unfold κ; linarith only [hβ]
  have hval : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n), ∀ t ∈ Icc (a n j) (b n j),
      |kacSechEval (X n ω) n t-gaussianRegularProcess t (G n ω)|≤(1/2:ℝ)^(gaussianMainCellRootThreshold n) := by
    filter_upwards [ae_kacReciprocal_C1_close_to_bilateralGaussian ξ g hg hc
      (by linarith only [hβ]) hβ₁ hκβ,hGpath] with ω hp hpath
    filter_upwards [hp,hgeom,eventually_mainComparison_error_le_halfPow_threshold hκ] with n hn hgeo hmargin j t ht
    rw [hpath n t]
    exact ((hn σ hσ t ⟨(hgeo j).1.trans ht.1,ht.2.trans (hgeo j).2.1⟩).1.le).trans hmargin
  exact ae_perturbed_row_shortCell_zeroCounts_lt_threshold X G hG M hM a b hL
    (hgeom.mono (fun n hn j => ⟨(Real.rpow_nonneg (Real.log_natCast_nonneg n) β).trans (hn j).1,
      (hn j).2.2.1,(hn j).2.2.2⟩)) hpre hval

end KacLimitSet2611

