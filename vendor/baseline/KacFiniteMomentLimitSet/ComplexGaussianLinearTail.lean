import KacFiniteMomentLimitSet.ProductPathLaws
import KacLimitSet2611.IndependentLocalMGFTail
import KacLimitSet2611.GaussianCoefficientSpace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem standardGaussian_weighted_mgf (c t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * (c * x))) (gaussianReal 0 1) ∧
      mgf (fun x : ℝ => c * x) (gaussianReal 0 1) t = Real.exp (t ^ 2 * (c ^ 2 / 2)) := by
  have hEq (x : ℝ) : t * (c * x) = (t * c) * x := by ring
  refine ⟨by simpa only [hEq] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * c), ?_⟩
  change (∫ x : ℝ, Real.exp (t * (c * x)) ∂gaussianReal 0 1) = _
  simp_rw [hEq]
  change mgf id (gaussianReal 0 1) (t * c) = _
  rw [mgf_id_gaussianReal]
  congr 1
  norm_num
  ring

theorem gaussian_weighted_linear_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {R : Measure Ω} [IsProbabilityMeasure R] {Z : Ω → ℕ → ℝ}
    (hZ : MeasurePreserving Z R gaussianCoefficientMeasure)
    (v : ι → ℕ) (hv : Function.Injective v) (c : ι → ℝ) {Q u : ℝ}
    (hQ : 0 ≤ Q) (hu : 0 < u) (hSquares : ∑ i, c i ^ 2 ≤ Q) :
    R.real {ω | 2 * (Real.sqrt ((Q / 2) * u) + u) < |∑ i, c i * Z ω (v i)|} ≤ 2 * Real.exp (-u) := by
  classical
  let X (i : ι) (ω : Ω) := c i * Z ω (v i)
  have hCoord (i : ι) := product_path_coordinate_preserving hZ (v i)
  have hX (i : ι) : Measurable (X i) := (hCoord i).measurable.const_mul _
  have hInd : iIndepFun X R := ((product_path_coordinate_independent hZ).precomp hv).comp
    (fun i x => c i * x) (fun _ => measurable_const.mul measurable_id)
  have hMgf (t : ℝ) (i : ι) : Integrable (fun ω => Real.exp (t * X i ω)) R ∧
      mgf (X i) R t ≤ Real.exp (t ^ 2 * (c i ^ 2 / 2)) := by
    have h := standardGaussian_weighted_mgf (c i) t
    exact exponential_integral_pullback (hCoord i) (fun x => c i * x)
      (measurable_const.mul measurable_id) t _ ⟨h.1, h.2.le⟩
  have hSum : (∑ i, c i ^ 2 / 2) ≤ Q / 2 := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hSquares (by norm_num)
  have h := measureReal_abs_independent_sum_gt_le_of_local_mgf hX hInd Finset.univ
    (fun i => c i ^ 2 / 2) (show (0 : ℝ) < 1 by norm_num) hu (by positivity : 0 ≤ Q / 2)
    hSum (fun t _ i _ => hMgf t i)
  simpa only [X, div_one] using h

theorem gaussian_complex_linear_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {R : Measure Ω} [IsProbabilityMeasure R] {Z : Ω → ℕ → ℝ}
    (hZ : MeasurePreserving Z R gaussianCoefficientMeasure)
    (v : ι → ℕ) (hv : Function.Injective v) (c : ι → ℂ) {Q u : ℝ}
    (hQ : 0 ≤ Q) (hu : 0 < u) (hSquares : ∑ i, ‖c i‖ ^ 2 ≤ Q) :
    R.real {ω | 4 * (Real.sqrt ((Q / 2) * u) + u) < ‖∑ i, c i * (Z ω (v i) : ℂ)‖} ≤ 4 * Real.exp (-u) := by
  classical
  let L := Real.sqrt ((Q / 2) * u) + u
  have hReSq : ∑ i, (c i).re ^ 2 ≤ Q := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hSquares
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (c i)) 2
  have hImSq : ∑ i, (c i).im ^ 2 ≤ Q := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hSquares
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (c i)) 2
  have hRe := gaussian_weighted_linear_tail hZ v hv (fun i => (c i).re) hQ hu hReSq
  have hIm := gaussian_weighted_linear_tail hZ v hv (fun i => (c i).im) hQ hu hImSq
  have hSub : {ω | 4 * L < ‖∑ i, c i * (Z ω (v i) : ℂ)‖} ⊆
      {ω | 2 * L < |∑ i, (c i).re * Z ω (v i)|} ∪ {ω | 2 * L < |∑ i, (c i).im * Z ω (v i)|} := by
    intro ω hBad
    by_contra hNot
    have hRe' : |∑ i, (c i).re * Z ω (v i)| ≤ 2 * L := le_of_not_gt (fun h => hNot (Or.inl h))
    have hIm' : |∑ i, (c i).im * Z ω (v i)| ≤ 2 * L := le_of_not_gt (fun h => hNot (Or.inr h))
    have hNorm := Complex.norm_le_abs_re_add_abs_im (∑ i, c i * (Z ω (v i) : ℂ))
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hNorm
    exact (not_lt_of_ge (hNorm.trans (by linarith only [hRe', hIm']))) hBad
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hRe hIm).trans_eq (by ring)))

end KacFiniteMomentLimitSet
