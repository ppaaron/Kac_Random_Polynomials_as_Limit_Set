import KacLimitSet2611.GaussianComplexBoundaryRatio
import KacLimitSet2611.GaussianBilateralLimsupUpper
import KacLimitSet2611.PressureLowerAnalytic

/-! The two-sided leading pressure for the actual Gaussian zero count at
nonnegative tilts. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem gaussianZeroCount_mgf_monotone (L : ℝ) :
    Monotone (mgf (gaussianZeroCount L) gaussianCoefficientMeasure) := by
  intro s t hst
  unfold mgf
  have hi := integral_mono (integrable_exp_gaussianZeroCount L s)
    (integrable_exp_gaussianZeroCount L t)
  apply hi
  intro ω
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))

theorem whFredholmKernelSeries_monotoneOn_nonneg {L : ℝ} (hL : 0 ≤ L) :
    MonotoneOn (whFredholmKernelSeries L) (Ici 0) := by
  intro p hp q _ hpq
  unfold whFredholmKernelSeries
  apply Summable.tsum_le_tsum _ (summable_whFredholmTerms L p hL) (summable_whFredholmTerms L q hL)
  intro k
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ p from hp) hpq _)
    (whFredholmCoeff_bounds L hL k).1

theorem tendsto_gaussianZeroCount_cgf_positive (θ : ℝ) (hθ : 0 ≤ θ) :
    Tendsto (fun L : ℝ => cgf (gaussianZeroCount L) gaussianCoefficientMeasure θ / L)
      atTop (𝓝 (kacPressure θ)) := by
  rcases hθ.eq_or_lt with hzero | hθ
  · subst θ
    simp [cgf,mgf,kacPressure_zero]
  let σ (q : ℝ) := Real.log (1+q)/2
  let P (q : ℝ) := 2*kacPressure (σ q)
  let U (L q : ℝ) := (mgf (gaussianZeroCount L) gaussianCoefficientMeasure (σ q))^2
  let V := whFredholmKernelSeries
  let b := Real.exp (2*θ)-1
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hsb : σ b = θ := by
    change Real.log (1+(Real.exp (2*θ)-1))/2 = θ
    rw [show 1+(Real.exp (2*θ)-1) = Real.exp (2*θ) by ring,Real.log_exp]
    ring
  have hP : ContinuousAt P b := by
    have hσ : ContinuousAt σ b := by
      have h := Real.continuousAt_log (show 1+b ≠ 0 by linarith)
      have ha : ContinuousAt (fun q : ℝ => 1+q) b := by fun_prop
      exact (h.comp ha).div_const 2
    have hψ := continuousOn_kacPressure.continuousAt
      (Ici_mem_nhds (show 0 < σ b by rw [hsb]; exact hθ))
    exact (hψ.comp hσ).const_mul 2
  have hBulk (q : ℝ) (hq : 0 < q) :
      Tendsto (fun L : ℝ => Real.log (V L q)/L) atTop (𝓝 (P q)) := by
    have ht := whLogDet_pressure_tilt (σ q)
    have he : Real.exp (2*σ q)-1 = q := by
      rw [show 2*σ q = Real.log (1+q) by dsimp only [σ]; ring,Real.exp_log (by linarith : 0 < 1+q)]
      ring
    rw [he] at ht
    exact ht
  have hU (L : ℝ) (_ : 0 < L) (q : ℝ) (_ : 0 < q) : 0 < U L q :=
    sq_pos_of_pos (gaussianZeroCount_mgf_pos L (σ q))
  have hV (L : ℝ) (hL : 0 < L) (q : ℝ) (hq : 0 < q) : 0 < V L q :=
    whFredholmKernelSeries_pos L q hL.le (by linarith)
  have hUm (L : ℝ) (_ : 0 < L) : MonotoneOn (U L) (Ioi 0) := by
    intro p hp q _ hpq
    have hσ : σ p ≤ σ q := by
      dsimp only [σ]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [show 0<p from hp])
        (add_le_add le_rfl hpq)) (by norm_num)
    exact pow_le_pow_left₀ (gaussianZeroCount_mgf_pos L (σ p)).le
      (gaussianZeroCount_mgf_monotone L hσ) 2
  have hVm (L : ℝ) (hL : 0 < L) : MonotoneOn (V L) (Ioi 0) :=
    (whFredholmKernelSeries_monotoneOn_nonneg hL.le).mono Ioi_subset_Ici_self
  have hBound (M : ℝ) (hM : 0 < M) :
      ∃ C ≥ 1, ∀ᶠ L : ℝ in atTop, ∀ q : ℂ, -(1/4:ℝ) < q.re → ‖q‖ ≤ M →
        ‖gaussianComplexBoundaryRatio L q‖ ≤ C*(1+L)^4 := by
    refine ⟨max 1 (complexEndpointConstant (2+M)),le_max_left _ _,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL q hq hqm
    exact (norm_gaussianComplexBoundaryRatio_le hL M hM.le hq hqm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hLower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ L : ℝ in atTop, P b-ε ≤ Real.log (U L b)/L :=
    eventually_lower_pressure_of_analytic_ratio P U V gaussianComplexBoundaryRatio (1/4)
      (by norm_num) 4 hU hV hUm hVm hBulk
      (fun L _ q hq => gaussianComplexBoundaryRatio_ofReal L (by linarith : -1 < q))
      (fun L _ => gaussianComplexBoundaryRatio_zero L)
      (fun _ hL => differentiableOn_gaussianComplexBoundaryRatio hL) hBound hb hP hε
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    filter_upwards [hLower (kacPressure θ-y) (sub_pos.mpr hy)] with L hL
    change 2*kacPressure (σ b)-(kacPressure θ-y) ≤
      Real.log ((mgf (gaussianZeroCount L) gaussianCoefficientMeasure (σ b))^2)/L at hL
    rw [hsb,Real.log_pow,Nat.cast_ofNat,mul_div_assoc] at hL
    unfold cgf
    linarith
  · intro y hy
    let C := endpointDeterminantConstant ((1-Real.exp θ)/2)
    have he := gaussianZeroCount_eventually_cgf_upper_of_polynomial_envelope θ C
      (endpointDeterminantConstant_pos _) 4
      ((eventually_gt_atTop (0:ℝ)).mono (fun L hL =>
        gaussianZeroCount_mgf_sq_le_Fredholm_polynomial hL hθ.le)) (y-kacPressure θ) (sub_pos.mpr hy)
    rwa [show kacPressure θ+(y-kacPressure θ) = y by ring] at he

end KacLimitSet2611
