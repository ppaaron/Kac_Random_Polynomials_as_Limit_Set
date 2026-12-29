import KacLimitSet2611.GaussianFiniteWindowTransfer
import KacLimitSet2611.GaussianFiniteTrimmedLimsup
import KacLimitSet2611.GaussianStationaryStrongLaw
import KacLimitSet2611.RootLimsup

/-! The actual finite Gaussian Kac polynomials on a common coefficient
sequence. The interior strong law and exterior limsup give the whole-line
limsup of Theorem 1.2(1) for standard Gaussian coefficients. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

private theorem tendsto_gaussianFiniteCoreLength_div_log :
    Tendsto (fun n : ℕ => 2*gaussianFiniteCoreEndpoint n/Real.log (n:ℝ)) atTop (𝓝 1) := by
  have h := tendsto_gaussianFiniteCoreEndpoint_div_log.const_mul 2
  norm_num at h
  simpa only [←mul_div_assoc] using h

private theorem core_subset_open_unit (n : ℕ) : Icc (-Real.tanh (gaussianFiniteCoreEndpoint n))
    (Real.tanh (gaussianFiniteCoreEndpoint n)) ⊆ Ioo (-1:ℝ) 1 := by
  intro x hx
  exact ⟨(neg_lt_neg (Real.tanh_lt_one _)).trans_le hx.1,hx.2.trans_lt (Real.tanh_lt_one _)⟩

/-- The interior strong law for the original finite polynomials
with a common standard Gaussian coefficient sequence. -/
theorem gaussianKac_ae_inner_normalized_count_tendsto :
    ∀ᵐ ξ ∂gaussianCoefficientMeasure,
      Tendsto (normalizedRootCount ξ (Icc (-1) 1)) atTop (𝓝 (1/Real.pi)) := by
  have hcore := ae_gaussianFiniteCore_count_eq (μ := gaussianCoefficientMeasure)
    (fun _ => id) (fun _ => MeasurePreserving.id _)
  have hgap := ae_finiteKacEvalRootCount_unit_gap_tendsto_zero (μ := gaussianCoefficientMeasure)
    (fun _ => id) (fun _ => MeasurePreserving.id _) (Icc (-1:ℝ) 1) Subset.rfl
    (fun n => (core_subset_open_unit n).trans Ioo_subset_Icc_self)
  filter_upwards [hcore,hgap,ae_gaussianCenteredZeroCount_strong_law,
    gaussianCoefficient_constant_ne_zero_ae] with ξ hξC hξG hξL hξ₀
  let b := gaussianFiniteCoreEndpoint
  let X (n : ℕ) := (finiteKacEvalRootCount n ξ (Icc (-Real.tanh (b n)) (Real.tanh (b n))):ℝ) /
    Real.log (n:ℝ)
  have hC : Tendsto X atTop (𝓝 (1/Real.pi)) := by
    have h := (hξL.comp tendsto_gaussianFiniteCoreLength_atTop).mul tendsto_gaussianFiniteCoreLength_div_log
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hξC,eventually_gaussianFiniteCoreLength_bounds,eventually_ge_atTop (2:ℕ)] with n hn hl hn₂
    have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hp : 0 < 2*b n := zero_lt_one.trans_le hl.1
    have hb : 2*b n/2=b n := by ring
    change gaussianCenteredZeroCount (2*b n) ξ/(2*b n)*(2*b n/Real.log (n:ℝ)) = X n
    unfold gaussianCenteredZeroCount
    rw [hb]
    change (gaussianIntervalZeroCount (-b n) (b n) ξ:ℝ)/(2*b n) * (2*b n/Real.log (n:ℝ)) =
      ({y | y∈Icc (-Real.tanh (b n)) (Real.tanh (b n)) ∧ kacEval ξ n y=0}.ncard:ℝ)/Real.log (n:ℝ)
    change {y | y∈Icc (-Real.tanh (b n)) (Real.tanh (b n)) ∧ kacEval ξ n y=0}.ncard =
      gaussianIntervalZeroCount (-b n) (b n) ξ at hn
    rw [hn]
    have hb₀ : b n ≠ 0 := ne_of_gt (by linarith only [hp])
    field_simp [hb₀,hlog.ne']
  change Tendsto (fun n => (finiteKacEvalRootCount n ξ (Icc (-1) 1):ℝ)/Real.log (n:ℝ) - X n) atTop
    (𝓝 0) at hξG
  have h := hξG.add hC
  rw [zero_add] at h
  apply h.congr
  intro n
  rw [sub_add_cancel,finiteKacEvalRootCount_eq_realRootCount hξ₀]
  rfl

private noncomputable def gaussianFiniteTrimmedExteriorNormalized (ω : ℤ → ℝ) (n : ℕ) : ℝ :=
  (realRootCount (kacPolynomial (gaussianForwardCoefficients ω) n) (gaussianFiniteExteriorCoreSet n):ℝ) /
    Real.log (n:ℝ)

private theorem ae_gaussianFiniteTrimmedExterior_bounded :
    ∀ᵐ ω ∂gaussianBilateralMeasure, IsBoundedUnder (· ≤ ·) atTop (gaussianFiniteTrimmedExteriorNormalized ω) := by
  let b := gaussianFiniteCoreEndpoint
  let A := kacPressure 1+3
  have hac := (tendsto_order.mp (tendsto_gaussianZeroCount_cgf_positive 1 zero_le_one)).2
    (kacPressure 1+1/2) (by linarith)
  have hcgf := eventually_gaussianDegreeInterval_cgf_log_bound_of_pressure
    tendsto_gaussianFiniteCoreLength_div_log 1 (1/2) (by norm_num) hac
  have hI := eventually_gaussianFiniteCoreLength_bounds.mono (fun n hn =>
    integrable_exp_gaussianDegreeIntervalZeroCount n (show -b n < b n by linarith [hn.1]) 1)
  have h := ae_eventually_lt_of_cgf_log_bound (C := 0) zero_le_one
    (show 1 < A*1-(kacPressure 1+2*(1/2)) by unfold A; linarith) hI
    (by simpa only [add_zero] using hcgf)
  filter_upwards [h,ae_gaussianBilateralFiniteTrimmed_count_eq] with ω hω he
  refine ⟨A,?_⟩
  change ∀ᶠ n : ℕ in atTop, gaussianFiniteTrimmedExteriorNormalized ω n ≤ A
  filter_upwards [hω,he] with n hn hn'
  unfold gaussianFiniteTrimmedExteriorNormalized gaussianForwardCoefficients
  rw [hn']
  exact hn.le

private theorem gaussianBilateralFiniteExterior_ae_bounded_limsup :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount (gaussianForwardCoefficients ω) {x | 1 < |x|}) ∧
      limsup (normalizedRootCount (gaussianForwardCoefficients ω) {x | 1 < |x|}) atTop=kacCriticalLevel := by
  let b := gaussianFiniteCoreEndpoint
  have hgap := ae_finiteKacEvalRootCount_unit_gap_tendsto_zero
    (fun n => gaussianBackwardCoefficients (n:ℤ))
    (fun n => ⟨measurable_gaussianBackwardCoefficients n,gaussianBackwardCoefficients_map n⟩)
    (Ioo (-1:ℝ) 1) Ioo_subset_Icc_self core_subset_open_unit
  filter_upwards [hgap,ae_gaussianFiniteTrimmedExterior_bounded,
    gaussianBilateralFiniteTrimmedExterior_ae_limsup_eq_critical,
    gaussianBilateral_coefficients_ne_zero_ae] with ω hg hb hlim hnz
  let ξ := gaussianForwardCoefficients ω
  let F := normalizedRootCount ξ {x | 1 < |x|}
  let T := gaussianFiniteTrimmedExteriorNormalized ω
  have hF (n : ℕ) : finiteKacEvalRootCount n (gaussianBackwardCoefficients n ω) (Ioo (-1:ℝ) 1) =
      realRootCount (kacPolynomial ξ n) {x | 1 < |x|} := by
    unfold finiteKacEvalRootCount
    rw [←kacEval_reverse_eq_gaussianBackwards n ω]
    exact reciprocalUnit_ncard_eq_exterior ξ n (hnz 0) (hnz n)
  have hT (n : ℕ) : finiteKacEvalRootCount n (gaussianBackwardCoefficients n ω)
      (Icc (-Real.tanh (b n)) (Real.tanh (b n))) =
      realRootCount (kacPolynomial ξ n) (gaussianFiniteExteriorCoreSet n) := by
    unfold finiteKacEvalRootCount
    rw [←kacEval_reverse_eq_gaussianBackwards n ω]
    exact reciprocalCore_ncard_eq_rootCount ξ n (Real.tanh (b n)) (hnz 0) (hnz n)
  have hg' : Tendsto (fun n => F n-T n) atTop (𝓝 0) := hg.congr (fun n => by
    change (finiteKacEvalRootCount n (gaussianBackwardCoefficients n ω) (Ioo (-1:ℝ) 1):ℝ) /
      Real.log (n:ℝ) -
      (finiteKacEvalRootCount n (gaussianBackwardCoefficients n ω)
        (Icc (-Real.tanh (b n)) (Real.tanh (b n))):ℝ)/Real.log (n:ℝ) = _
    rw [hF,hT]; rfl)
  change limsup T atTop=kacCriticalLevel at hlim
  have he : F=fun n => (F n-T n)+T n := funext (fun n => (sub_add_cancel _ _).symm)
  have hlo : IsBoundedUnder (· ≥ ·) atTop T := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ T n
    exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  have hlimF : limsup F atTop=kacCriticalLevel := calc
    _ = limsup (fun n => (F n-T n)+T n) atTop := congrArg (fun u => limsup u atTop) he
    _ = _ := by rw [limsup_add_of_tendsto hg' hlo hb,zero_add,hlim]
  refine ⟨?_,hlimF⟩
  obtain ⟨C,hC⟩ := hb
  change ∀ᶠ n : ℕ in atTop, T n ≤ C at hC
  refine ⟨C+1,?_⟩
  change ∀ᶠ n : ℕ in atTop, F n ≤ C+1
  filter_upwards [hC,hg'.eventually (eventually_le_nhds zero_lt_one)] with n hn hn'
  linarith only [hn,hn']

/-- The exact exterior limsup for the original finite Gaussian Kac polynomials. -/
theorem gaussianKac_ae_exterior_limsup_eq_critical :
    ∀ᵐ ξ ∂gaussianCoefficientMeasure,
      limsup (normalizedRootCount ξ {x | 1 < |x|}) atTop=kacCriticalLevel :=
  ae_gaussianCoefficient_of_ae_gaussianForward
    (gaussianBilateralFiniteExterior_ae_bounded_limsup.mono (fun _ h => h.2))

/-- The almost sure whole-line upper limit in Theorem 1.2(1) for the common
standard Gaussian sequence, counting distinct real roots. -/
theorem gaussianKac_ae_limsup_eq_one_div_pi_add_critical :
    ∀ᵐ ξ ∂gaussianCoefficientMeasure,
      limsup (normalizedRootCount ξ univ) atTop=1/Real.pi+kacCriticalLevel := by
  apply ae_gaussianCoefficient_of_ae_gaussianForward
  filter_upwards [gaussianForwardCoefficients_preserving.quasiMeasurePreserving.ae
    gaussianKac_ae_inner_normalized_count_tendsto,
    gaussianBilateralFiniteExterior_ae_bounded_limsup] with ω hI hE
  rw [total_limsup_eq_inner_add_exterior hI hE.1,hE.2]

end KacLimitSet2611
