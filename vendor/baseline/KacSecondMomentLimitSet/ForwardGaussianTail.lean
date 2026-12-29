import KacFiniteMomentLimitSet.GaussianCoreTailScales
import KacFiniteMomentLimitSet.GaussianComplexEuler
import KacLimitSet2611.GaussianForwardSignedLaw

set_option autoImplicit false

open KacLimitSet2611 KacFiniteMomentLimitSet Polynomial Filter
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

def forwardBilateralExtension (n : ℕ) (g : ℕ → ℝ) (k : ℤ) : ℝ :=
  g (Int.toNat ((n : ℤ) - k))

theorem forwardBilateralExtension_backward (n : ℕ) (g : ℕ → ℝ) :
    gaussianBackwardCoefficients n (forwardBilateralExtension n g) = g := by
  funext j
  simp only [gaussianBackwardCoefficients, forwardBilateralExtension, sub_sub_cancel,
    Int.toNat_natCast]

theorem forwardBilateralExtension_negative (n : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    gaussianNegativeCoefficients (forwardBilateralExtension n g) k = g (k + (n + 1)) := by
  unfold gaussianNegativeCoefficients forwardBilateralExtension
  congr 1
  omega

theorem forwardBilateralExtension_forward (n : ℕ) (g : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    gaussianForwardCoefficients (forwardBilateralExtension n g) (n - j) = g j := by
  unfold gaussianForwardCoefficients forwardBilateralExtension
  congr 1
  omega

theorem gaussianComplexSechSeries_signed_eq (g : ℕ → ℝ) (σ : ℝ) (z : ℂ) :
    gaussianComplexSechSeries (signedKacCoefficients σ g) z =
      (Complex.cosh z)⁻¹ * gaussianComplexPowerSeries g ((σ : ℂ) * Complex.tanh z) := by
  simp only [gaussianComplexSechSeries, filteredGaussianRaw, filteredComplexPowerSeries,
    eval_one, one_mul, gaussianComplexPowerSeries, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply tsum_congr
  intro j
  simp only [signedKacCoefficients, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  ring

theorem complexNormalizedSection_eq_kacPolynomial (g : ℕ → ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) :
    complexNormalizedSection (signedKacCoefficients σ g) n z =
      (Complex.cosh z)⁻¹ * (kacPolynomial g n).eval₂ Complex.ofRealHom ((σ : ℂ) * Complex.tanh z) := by
  simp only [complexNormalizedSection, kacPolynomial, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    signedKacCoefficients, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofRealHom_eq_coe, mul_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem forward_gaussian_core_tail_uniform_tolerance {κ C : ℝ}
    (hκ : κ < 1) (hC : 0 ≤ C) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      ∀ g : ℕ → ℝ, (∀ k : ℕ, |g (k + (n + 1))| ≤ C * T * ((k : ℝ) + 1)) →
      ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → z.re ≤ gaussianCoreRight T →
        ‖gaussianComplexSechSeries (signedKacCoefficients σ g) z -
          (Complex.cosh z)⁻¹ * (kacPolynomial g n).eval₂ Complex.ofRealHom ((σ : ℂ) * Complex.tanh z)‖ ≤
            Real.exp (-D * T ^ κ) := by
  filter_upwards [gaussian_core_tail_uniform_tolerance hκ hC D] with T hT
  intro n hn g hg σ hσ z hx hy hz
  have hRaw : complexGaussianDegreeRaw n (forwardBilateralExtension n g) σ z =
      gaussianComplexSechSeries (signedKacCoefficients σ g) z := by
    rw [gaussianComplexSechSeries_signed_eq]
    unfold complexGaussianDegreeRaw
    rw [forwardBilateralExtension_backward]
  have hPartial :
      complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients (forwardBilateralExtension n g) (n - j)) n z =
        (Complex.cosh z)⁻¹ * (kacPolynomial g n).eval₂ Complex.ofRealHom ((σ : ℂ) * Complex.tanh z) := by
    rw [← complexNormalizedSection_eq_kacPolynomial]
    unfold complexNormalizedSection
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [forwardBilateralExtension_forward n g (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl
  have hEnvelope (k : ℕ) :
      |gaussianNegativeCoefficients (forwardBilateralExtension n g) k| ≤ C * T * ((k : ℝ) + 1) := by
    rw [forwardBilateralExtension_negative]
    exact hg k
  simpa only [hRaw, hPartial] using hT n hn (forwardBilateralExtension n g) hEnvelope σ hσ z hx hy hz

end KacSecondMomentLimitSet
