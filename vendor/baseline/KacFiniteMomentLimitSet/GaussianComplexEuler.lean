import KacFiniteMomentLimitSet.ComplexPowerSeriesEuler
import KacFiniteMomentLimitSet.ComplexPolynomialEuler

set_option autoImplicit false

open Polynomial Finset Set Metric Filter MeasureTheory KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem filteredGaussianRaw_euler (sample : ℕ → ℝ)
    (hSum : ∀ P : ℝ[X], ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => ‖P.eval (n : ℝ) * sample n‖ * r ^ n))
    (P : ℝ[X]) {z : ℂ} (hRe : 0 ≤ z.re) (hIm : |z.im| ≤ 1 / 4) :
    (Complex.tanh z * Complex.cosh z ^ 2) * deriv (filteredGaussianRaw P sample) z =
      filteredGaussianRaw (P * X) sample z := by
  have hc := complex_cosh_strip_ne_zero hRe hIm
  have ht := complex_tanh_strip_lt_one hRe hIm
  have hSeries := filteredComplexPowerSeries_hasDerivAt sample hSum P ht
  have hRaw : HasDerivAt (filteredGaussianRaw P sample)
      ((∑' n : ℕ, ((P.eval (n : ℝ) * sample n : ℝ) : ℂ) * (n : ℂ) * Complex.tanh z ^ (n - 1)) *
        ((Complex.cosh z)⁻¹ ^ 2)) z := hSeries.comp z (hasDerivAt_complex_tanh_reciprocal hc)
  have hEuler := filteredComplexPowerSeries_euler sample hSum P ht
  rw [hSeries.deriv] at hEuler
  rw [hRaw.deriv]
  calc
    _ = Complex.tanh z *
        (∑' n : ℕ, ((P.eval (n : ℝ) * sample n : ℝ) : ℂ) * (n : ℂ) * Complex.tanh z ^ (n - 1)) := by
      field_simp
    _ = _ := hEuler

theorem complexTanhEulerIteration_raw (j : ℕ) (sample : ℕ → ℝ)
    (hSum : ∀ P : ℝ[X], ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => ‖P.eval (n : ℝ) * sample n‖ * r ^ n))
    (P : ℝ[X]) {z : ℂ} (hRe : 0 < z.re) (hIm : |z.im| < 1 / 4) :
    complexTanhEulerIteration j (filteredGaussianRaw P sample) z =
      filteredGaussianRaw (P * X ^ j) sample z := by
  induction j generalizing z with
  | zero => simp only [complexTanhEulerIteration, pow_zero, mul_one]
  | succ j ih =>
    have hEq : complexTanhEulerIteration j (filteredGaussianRaw P sample) =ᶠ[𝓝 z]
        filteredGaussianRaw (P * X ^ j) sample := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hRe,
        (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hIm] with w hwRe hwIm
      exact ih hwRe hwIm
    rw [complexTanhEulerIteration]
    dsimp only
    rw [hEq.deriv_eq, filteredGaussianRaw_euler sample hSum _ hRe.le hIm.le]
    congr 1
    rw [pow_succ, mul_assoc]

theorem complexTanhEulerIteration_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (j : ℕ) :
    complexTanhEulerIteration j f =ᶠ[𝓝 z] complexTanhEulerIteration j g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    filter_upwards [ih.deriv] with w hw
    dsimp only [complexTanhEulerIteration]
    rw [hw]

theorem filteredComplexPowerSeries_monomial_sum (sample : ℕ → ℝ)
    (hSum : ∀ P : ℝ[X], ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => ‖P.eval (n : ℝ) * sample n‖ * r ^ n))
    (k : ℕ) (P : ℝ[X]) (hDegree : P.natDegree ≤ k) {w : ℂ} (hw : ‖w‖ < 1) :
    filteredComplexPowerSeries P sample w =
      ∑ j ∈ range (k + 1), (P.coeff j : ℂ) * filteredComplexPowerSeries (X ^ j) sample w := by
  have hAbs (j : ℕ) : Summable (fun n : ℕ =>
      (P.coeff j : ℂ) * (((X ^ j : ℝ[X]).eval (n : ℝ) * sample n : ℝ) : ℂ) * w ^ n) := by
    have hMono : Summable (fun n : ℕ => (((X ^ j : ℝ[X]).eval (n : ℝ) * sample n : ℝ) : ℂ) * w ^ n) := by
      apply Summable.of_norm
      simpa only [norm_mul, Complex.norm_real, norm_pow] using hSum (X ^ j) ‖w‖ (norm_nonneg _) hw
    simpa only [mul_assoc] using hMono.mul_left (P.coeff j : ℂ)
  unfold filteredComplexPowerSeries gaussianComplexPowerSeries
  calc
    _ = ∑' n : ℕ, ∑ j ∈ range (k + 1),
        (P.coeff j : ℂ) * (((X ^ j : ℝ[X]).eval (n : ℝ) * sample n : ℝ) : ℂ) * w ^ n := by
      apply tsum_congr
      intro n
      dsimp only
      rw [Polynomial.eval_eq_sum_range' (p := P) (n := k + 1) (by omega), sum_mul]
      push_cast
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      simp only [eval_pow, eval_X]
      push_cast
      ring
    _ = ∑ j ∈ range (k + 1), ∑' n : ℕ,
        (P.coeff j : ℂ) * (((X ^ j : ℝ[X]).eval (n : ℝ) * sample n : ℝ) : ℂ) * w ^ n :=
      Summable.tsum_finsetSum (fun j _ => hAbs j)
    _ = _ := by simp only [mul_assoc, tsum_mul_left]

noncomputable def gaussianComplexSechSeries (sample : ℕ → ℝ) (z : ℂ) : ℂ :=
  filteredGaussianRaw 1 sample z / Complex.cosh z

theorem gaussianComplexSechSeries_real_agreement_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianComplexSechSeries sample (u : ℂ) = (gaussianRegularProcess u sample : ℂ) := by
  filter_upwards [gaussianRegularProcess_ae_path, gaussianAnalyticProcess_powerSeries_ae] with sample hRegular hSeries
  intro u
  rw [hRegular u, hSeries u, gaussianComplexSechSeries, filteredGaussianRaw_ofReal, ← Complex.ofReal_cosh,
    ← Complex.ofReal_div]
  congr 1
  simp only [eval_one, one_mul]
  rw [div_eq_mul_inv, mul_comm]

theorem filteredGaussianComplexProcess_eq_Euler_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ k : ℕ, ∀ P : ℝ[X], P.natDegree ≤ k →
      ∀ z : ℂ, 0 < z.re → |z.im| < 1 / 4 →
        filteredGaussianComplexProcess P sample z =
          complexPolynomialTanhEuler k P (fun w => Complex.cosh w * gaussianComplexSechSeries sample w) z /
            Complex.sqrt (filteredComplexVariance P z) := by
  filter_upwards [polynomialGaussian_allRadii_ae] with sample hSum
  intro k P hDegree z hRe hIm
  have hc := complex_cosh_strip_ne_zero hRe.le hIm.le
  have hEq : (fun w => Complex.cosh w * gaussianComplexSechSeries sample w) =ᶠ[𝓝 z]
      filteredGaussianRaw 1 sample := by
    filter_upwards [Complex.continuous_cosh.continuousAt.eventually_ne hc] with w hw
    dsimp only [gaussianComplexSechSeries]
    field_simp
  unfold filteredGaussianComplexProcess complexPolynomialTanhEuler
  congr 1
  calc
    _ = ∑ j ∈ range (k + 1), (P.coeff j : ℂ) * filteredGaussianRaw (X ^ j) sample z :=
      filteredComplexPowerSeries_monomial_sum sample hSum k P hDegree (complex_tanh_strip_lt_one hRe.le hIm.le)
    _ = _ := by
      apply sum_congr rfl
      intro j _
      congr 1
      rw [(complexTanhEulerIteration_congr hEq j).eq_of_nhds,
        complexTanhEulerIteration_raw j sample hSum 1 hRe hIm, one_mul]

end KacFiniteMomentLimitSet
