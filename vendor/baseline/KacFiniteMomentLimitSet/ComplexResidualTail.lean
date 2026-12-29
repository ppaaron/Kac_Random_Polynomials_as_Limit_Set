import KacFiniteMomentLimitSet.WeightedResidualTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem actual_complex_residual_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B L Q u : ℝ} (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B)
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    {Z : Ω → ℕ → ℝ × ℝ}
    (hZ : MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)))
    (v : ι → ℕ) (hv : Function.Injective v) (b : ι → ℝ) (c : ι → ℂ)
    (hb : ∀ i, B ≤ b i) (hL : 0 < L) (hQ : 0 ≤ Q) (hu : 0 < u)
    (hBound : ∀ i, ‖c i‖ * b i ≤ L) (hSquares : ∑ i, ‖c i‖ ^ 2 ≤ Q) :
    R.real {ω | 4 * (Real.sqrt ((Real.exp 1 * (4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν))) * Q * u) + 4 * L * u) <
      ‖∑ i, c i * (((filledResidual (b i) (Z ω (v i)) - ∫ z, filledResidual (b i) z ∂filledPairLaw ν B : ℝ)) : ℂ)‖} ≤
        4 * Real.exp (-u) := by
  classical
  let m (i : ι) := ∫ z, filledResidual (b i) z ∂filledPairLaw ν B
  let e (i : ι) (ω : Ω) := filledResidual (b i) (Z ω (v i)) - m i
  let g := Real.sqrt ((Real.exp 1 * (4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν))) * Q * u) + 4 * L * u
  have hReBound (i : ι) : |(c i).re| * b i ≤ L :=
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (hB.le.trans (hb i))).trans (hBound i)
  have hImBound (i : ι) : |(c i).im| * b i ≤ L :=
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (hB.le.trans (hb i))).trans (hBound i)
  have hReSquares : ∑ i, (c i).re ^ 2 ≤ Q := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hSquares
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (c i)) 2
  have hImSquares : ∑ i, (c i).im ^ 2 ≤ Q := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hSquares
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (c i)) 2
  have hRe := actual_weighted_residual_tail hMass hB hp hM hZ v hv b (fun i => (c i).re)
    hb hL hQ hu hReBound hReSquares
  have hIm := actual_weighted_residual_tail hMass hB hp hM hZ v hv b (fun i => (c i).im)
    hb hL hQ hu hImBound hImSquares
  have hSub : {ω | 4 * g < ‖∑ i, c i * ((e i ω : ℝ) : ℂ)‖} ⊆
      {ω | 2 * g < |∑ i, (c i).re * e i ω|} ∪ {ω | 2 * g < |∑ i, (c i).im * e i ω|} := by
    intro ω hBad
    by_contra hNot
    have hRe' : |∑ i, (c i).re * e i ω| ≤ 2 * g := le_of_not_gt (fun h => hNot (Or.inl h))
    have hIm' : |∑ i, (c i).im * e i ω| ≤ 2 * g := le_of_not_gt (fun h => hNot (Or.inr h))
    have hNorm := Complex.norm_le_abs_re_add_abs_im (∑ i, c i * ((e i ω : ℝ) : ℂ))
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hNorm
    exact (not_lt_of_ge (hNorm.trans (by linarith only [hRe', hIm']))) hBad
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hRe hIm).trans_eq (by ring)))

end KacFiniteMomentLimitSet
