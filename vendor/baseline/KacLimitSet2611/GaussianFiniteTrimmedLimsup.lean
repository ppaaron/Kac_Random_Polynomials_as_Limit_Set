import KacLimitSet2611.GaussianFiniteCoreComparison
import KacLimitSet2611.ReciprocalCoreRootCounts
import KacLimitSet2611.GaussianBilateralLimsupLower

/-! Reciprocal inversion transfers the bilateral result to the actual
finite Gaussian polynomial outside the shrinking boundary region. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def gaussianFiniteExteriorCoreSet (n : ℕ) : Set ℝ :=
  {x | x≠0 ∧ |x⁻¹|≤Real.tanh (gaussianFiniteCoreEndpoint n)}

theorem gaussianFiniteExteriorCoreSet_subset_exterior (n : ℕ) :
    gaussianFiniteExteriorCoreSet n ⊆ {x | 1 < |x|} := by
  intro x hx
  have h : |x⁻¹|<1 := hx.2.trans_lt (Real.tanh_lt_one _)
  rw [abs_inv,inv_lt_one₀ (abs_pos.mpr hx.1)] at h
  exact h

theorem gaussianBilateral_coefficients_ne_zero_ae :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ j : ℤ, ω j≠0 := by
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have h : ∀ᵐ x ∂gaussianReal 0 1, x≠0 := by rw [ae_iff]; simp
  apply ae_all_iff.mpr
  intro j
  have hlaw : HasLaw (fun ω : ℤ → ℝ => ω j) (gaussianReal 0 1) gaussianBilateralMeasure :=
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 1) j⟩
  exact (hlaw.ae_iff (by fun_prop)).mpr h

theorem kacEval_reverse_eq_gaussianBackwards (n : ℕ) (ω : ℤ → ℝ) :
    kacEval (fun k => ω ((n-k:ℕ):ℤ)) n=kacEval (gaussianBackwardCoefficients n ω) n := by
  funext y
  unfold kacEval
  apply Finset.sum_congr rfl
  intro k hk
  have h : k≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  change ω ((n-k:ℕ):ℤ) * y^k = _
  rw [Nat.cast_sub h,gaussianBackwardCoefficients]

theorem ae_gaussianBilateralFiniteTrimmed_count_eq :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ᶠ n : ℕ in atTop,
      realRootCount (kacPolynomial (fun j => ω (j:ℤ)) n) (gaussianFiniteExteriorCoreSet n) =
        gaussianDegreeIntervalZeroCount n (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n) ω := by
  have h := ae_gaussianFiniteCore_count_eq (fun n => gaussianBackwardCoefficients (n:ℤ))
    (fun n => ⟨measurable_gaussianBackwardCoefficients n,gaussianBackwardCoefficients_map n⟩)
  filter_upwards [h,gaussianBilateral_coefficients_ne_zero_ae] with ω hω hnz
  filter_upwards [hω] with n hn
  let b := gaussianFiniteCoreEndpoint n
  have he := reciprocalCore_ncard_eq_rootCount (fun j => ω (j:ℤ)) n (Real.tanh b) (hnz 0) (hnz n)
  change {y | y∈Icc (-Real.tanh b) (Real.tanh b) ∧ kacEval (fun j => ω ((n-j:ℕ):ℤ)) n y=0}.ncard =
    realRootCount _ (gaussianFiniteExteriorCoreSet n) at he
  rw [kacEval_reverse_eq_gaussianBackwards] at he
  exact he.symm.trans hn

private theorem exterior_center_eq_of_nonneg (n : ℤ) {b : ℝ} (hb : 0≤b) (ω : ℤ → ℝ) :
    gaussianDegreeExteriorZeroCount n 0 b ω=gaussianDegreeIntervalZeroCount n (-b) b ω := by
  have he : Icc (-b) (-(0:ℝ)) ∪ Icc (0:ℝ) b=Icc (-b) b := by
    rw [neg_zero]
    exact Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr hb) hb
  unfold gaussianDegreeExteriorZeroCount gaussianDegreeIntervalZeroCount gaussianDegreeProcess
    gaussianIntervalZeroCount
  rw [he]

theorem gaussianBilateralFiniteTrimmedExterior_ae_limsup_eq_critical :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      limsup (fun n : ℕ => (realRootCount (kacPolynomial (fun j => ω (j:ℤ)) n)
        (gaussianFiniteExteriorCoreSet n):ℝ)/Real.log (n:ℝ)) atTop=kacCriticalLevel := by
  have hwin : ∀ᶠ n : ℕ in atTop, 0≤(0:ℝ) ∧ 0<gaussianFiniteCoreEndpoint n :=
    eventually_gaussianFiniteCoreLength_bounds.mono (fun _ h => ⟨le_rfl,by linarith [h.1]⟩)
  have h0 : Tendsto (fun n : ℕ => (0:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by simp
  have h := gaussianDegreeExterior_ae_limsup_eq_critical (fun _ => 0) gaussianFiniteCoreEndpoint
    hwin h0 tendsto_gaussianFiniteCoreEndpoint_div_log
  filter_upwards [h,ae_gaussianBilateralFiniteTrimmed_count_eq] with ω hω he
  refine (limsup_congr ?_).trans hω
  filter_upwards [he,hwin] with n hn hb
  rw [hn,exterior_center_eq_of_nonneg n hb.2.le]

theorem ae_gaussianBilateralFiniteExterior_frequently_ge_of_lt_critical
    {c : ℝ} (hc : 0<c) (hC : c<kacCriticalLevel) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∃ᶠ n : ℕ in atTop,
      c≤(realRootCount (kacPolynomial (fun j => ω (j:ℤ)) n) {x | 1 < |x|}:ℝ)/Real.log (n:ℝ) := by
  have hwin : ∀ᶠ n : ℕ in atTop, 0≤(0:ℝ) ∧ 0<gaussianFiniteCoreEndpoint n :=
    eventually_gaussianFiniteCoreLength_bounds.mono (fun _ h => ⟨le_rfl,by linarith [h.1]⟩)
  have h0 : Tendsto (fun n : ℕ => (0:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by simp
  have h := ae_gaussianDegreeExterior_frequently_ge_of_lt_critical (fun _ => 0)
    gaussianFiniteCoreEndpoint hwin h0 tendsto_gaussianFiniteCoreEndpoint_div_log hc hC
  filter_upwards [h,ae_gaussianBilateralFiniteTrimmed_count_eq] with ω hω he
  exact (hω.and_eventually (he.and (hwin.and (eventually_ge_atTop (1:ℕ))))).mono (fun n hn => by
    obtain ⟨h₁,h₂,hw,hn₁⟩ := hn
    rw [exterior_center_eq_of_nonneg n hw.2.le,←h₂] at h₁
    have hmono := realRootCount_mono (kacPolynomial (fun j => ω (j:ℤ)) n)
      (gaussianFiniteExteriorCoreSet_subset_exterior n)
    exact h₁.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast hmono)
      (Real.log_nonneg (by exact_mod_cast hn₁))))

end KacLimitSet2611
