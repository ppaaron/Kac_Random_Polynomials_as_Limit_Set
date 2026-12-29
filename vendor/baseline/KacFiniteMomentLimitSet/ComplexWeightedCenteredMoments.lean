import KacFiniteMomentLimitSet.WeightedCenteredExponential
import KacFiniteMomentLimitSet.NonnegativeExponentialMoments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem independent_complex_weighted_centered_exponential
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (B V : ι → ℝ) (c : ι → ℂ) (hB : ∀ i, 0 ≤ B i) (hV : ∀ i, 0 ≤ V i)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i)
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ V i)
    {L : ℝ} (hL : 0 < L) (hRadius : ∀ i, ‖c i‖ * B i ≤ L)
    (hVariance : (∑ i, V i * ‖c i‖ ^ 2) ≤ L ^ 2) :
    Integrable (fun ω => Real.exp (‖∑ i, (X i ω : ℂ) * c i‖ / (2 * L))) P ∧
      (∫ ω, Real.exp (‖∑ i, (X i ω : ℂ) * c i‖ / (2 * L)) ∂P) ≤ 4 * Real.exp (Real.exp 1) := by
  have hPart (part : ℂ → ℝ) (hPart : ∀ z, |part z| ≤ ‖z‖) :
      Integrable (fun ω => Real.exp (|∑ i, part (c i) * X i ω| / L)) P ∧
        (∫ ω, Real.exp (|∑ i, part (c i) * X i ω| / L) ∂P) ≤ 2 * Real.exp (Real.exp 1) := by
    apply independent_weighted_centered_absolute_exponential X hX hInd B V (fun i => part (c i)) hBound hMean hSecond hL
    · intro i
      exact (mul_le_mul_of_nonneg_right (hPart (c i)) (hB i)).trans (hRadius i)
    · apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hVariance
      have h := pow_le_pow_left₀ (abs_nonneg _) (hPart (c i)) 2
      rw [sq_abs] at h
      exact mul_le_mul_of_nonneg_left h (hV i)
  let Z (ω : Ω) : ℂ := ∑ i, (X i ω : ℂ) * c i
  have hZMeas : Measurable Z := by dsimp only [Z]; fun_prop
  have hRe (ω : Ω) : (Z ω).re = ∑ i, (c i).re * X i ω := by
    simp only [Z, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hIm (ω : Ω) : (Z ω).im = ∑ i, (c i).im * X i ω := by
    simp only [Z, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hReMom := hPart Complex.re Complex.abs_re_le_norm
  have hImMom := hPart Complex.im Complex.abs_im_le_norm
  have hReInt : Integrable (fun ω => Real.exp (|(Z ω).re| / L)) P := by simpa only [hRe] using hReMom.1
  have hImInt : Integrable (fun ω => Real.exp (|(Z ω).im| / L)) P := by simpa only [hIm] using hImMom.1
  have hPoint (ω : Ω) : Real.exp (‖Z ω‖ / (2 * L)) ≤
      Real.exp (|(Z ω).re| / L) + Real.exp (|(Z ω).im| / L) := by
    have hNorm := Complex.norm_le_abs_re_add_abs_im (Z ω)
    rcases le_total |(Z ω).re| |(Z ω).im| with hMax | hMax
    · apply le_trans (Real.exp_le_exp.mpr (show ‖Z ω‖ / (2 * L) ≤ |(Z ω).im| / L from ?_))
        (le_add_of_nonneg_left (Real.exp_pos _).le)
      calc
        _ = (‖Z ω‖ / 2) / L := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hNorm, hMax]) hL.le
    · apply le_trans (Real.exp_le_exp.mpr (show ‖Z ω‖ / (2 * L) ≤ |(Z ω).re| / L from ?_))
        (le_add_of_nonneg_right (Real.exp_pos _).le)
      calc
        _ = (‖Z ω‖ / 2) / L := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hNorm, hMax]) hL.le
  have hInt : Integrable (fun ω => Real.exp (‖Z ω‖ / (2 * L))) P := by
    apply (hReInt.add hImInt).mono' ((hZMeas.norm.div_const _).exp.aestronglyMeasurable)
    exact ae_of_all _ (fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hPoint ω)
  refine ⟨hInt, ?_⟩
  have h := integral_mono hInt (hReInt.add hImInt) hPoint
  simp only [Pi.add_apply] at h
  rw [integral_add hReInt hImInt] at h
  have hReBound : (∫ ω, Real.exp (|(Z ω).re| / L) ∂P) ≤ 2 * Real.exp (Real.exp 1) := by simpa only [hRe] using hReMom.2
  have hImBound : (∫ ω, Real.exp (|(Z ω).im| / L) ∂P) ≤ 2 * Real.exp (Real.exp 1) := by simpa only [hIm] using hImMom.2
  linarith only [h, hReBound, hImBound]

theorem independent_complex_weighted_centered_power_moments
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (B V : ι → ℝ) (c : ι → ℂ) (hB : ∀ i, 0 ≤ B i) (hV : ∀ i, 0 ≤ V i)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i)
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ V i)
    {L : ℝ} (hL : 0 < L) (hRadius : ∀ i, ‖c i‖ * B i ≤ L)
    (hVariance : (∑ i, V i * ‖c i‖ ^ 2) ≤ L ^ 2) (n : ℕ) :
    Integrable (fun ω => ‖∑ i, (X i ω : ℂ) * c i‖ ^ n) P ∧
      (∫ ω, ‖∑ i, (X i ω : ℂ) * c i‖ ^ n ∂P) ≤
        (4 * Real.exp (Real.exp 1)) * (n.factorial : ℝ) * (2 * L) ^ n := by
  have h := independent_complex_weighted_centered_exponential X hX hInd B V c hB hV hBound hMean hSecond hL hRadius hVariance
  have hMeas : Measurable (fun ω => ‖∑ i, (X i ω : ℂ) * c i‖) := by fun_prop
  exact nonnegative_power_moment_of_exponential _ hMeas.aestronglyMeasurable
    (ae_of_all _ (fun _ => norm_nonneg _)) (by positivity : (0 : ℝ) < 2 * L) h.1 h.2 n

end KacFiniteMomentLimitSet
