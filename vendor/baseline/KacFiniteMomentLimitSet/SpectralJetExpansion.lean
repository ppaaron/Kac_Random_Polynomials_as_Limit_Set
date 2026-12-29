import KacFiniteMomentLimitSet.GaussianSpectralMoments

set_option autoImplicit false

open MeasureTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def spectralJetFeature (n : ℕ) (u freq : ℝ) : ℂ :=
  (Complex.I * (freq : ℂ)) ^ n * Complex.exp (Complex.I * ((freq * u : ℝ) : ℂ))

noncomputable def spectralJetAmplitude {ι : Type*} [Fintype ι] (a : ι → ℝ) (n : ι → ℕ) (u : ι → ℝ) (freq : ℝ) : ℂ :=
  ∑ i, (a i : ℂ) * spectralJetFeature (n i) (u i) freq

theorem spectralJetFeature_mul_conj (p q : ℕ) (u v freq : ℝ) :
    spectralJetFeature p u freq * (starRingEnd ℂ) (spectralJetFeature q v freq) =
      (-1 : ℂ) ^ q * spectralJetFeature (p + q) (u - v) freq := by
  have hBase : (starRingEnd ℂ) (Complex.I * (freq : ℂ)) = -(Complex.I * (freq : ℂ)) := by
    simp
  have hExponent : (starRingEnd ℂ) (Complex.I * ((freq * v : ℝ) : ℂ)) = -Complex.I * ((freq * v : ℝ) : ℂ) := by
    simp
  have hPhase : Complex.exp (Complex.I * ((freq * u : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((freq * v : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((freq * (u - v) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold spectralJetFeature
  rw [map_mul, map_pow, hBase, ← Complex.exp_conj, hExponent, neg_pow]
  calc
    _ = (-1 : ℂ) ^ q * (Complex.I * (freq : ℂ)) ^ (p + q) *
        (Complex.exp (Complex.I * ((freq * u : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((freq * v : ℝ) : ℂ))) := by
      rw [pow_add]
      ring
    _ = _ := by rw [hPhase]; ring

theorem spectralJetAmplitude_square_expansion {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (n : ι → ℕ) (u : ι → ℝ) (freq : ℝ) :
    ((‖spectralJetAmplitude a n u freq‖ ^ 2 : ℝ) : ℂ) * (gaussianSpectralDensity freq : ℂ) =
      ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (-1 : ℂ) ^ n j *
        gaussianSpectralJetIntegrand (n i + n j) (u i - u j) freq := by
  classical
  rw [Complex.sq_norm, ← Complex.mul_conj]
  unfold spectralJetAmplitude
  rw [map_sum, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_mul, Complex.conj_ofReal]
  calc
    _ = ((a i * a j : ℝ) : ℂ) *
        (spectralJetFeature (n i) (u i) freq * (starRingEnd ℂ) (spectralJetFeature (n j) (u j) freq)) *
          (gaussianSpectralDensity freq : ℂ) := by push_cast; ring
    _ = _ := by
      rw [spectralJetFeature_mul_conj]
      unfold spectralJetFeature gaussianSpectralJetIntegrand
      ring

set_option backward.isDefEq.respectTransparency false in
theorem spectralJetAmplitude_square_integrable {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (n : ι → ℕ) (u : ι → ℝ) :
    Integrable (fun freq : ℝ => ‖spectralJetAmplitude a n u freq‖ ^ 2 * gaussianSpectralDensity freq) := by
  classical
  have hTerm (i j : ι) : Integrable (fun freq : ℝ => ((a i * a j : ℝ) : ℂ) * (-1 : ℂ) ^ n j *
      gaussianSpectralJetIntegrand (n i + n j) (u i - u j) freq) :=
    (gaussianSpectralJetIntegrand_integrable _ _).const_mul _
  have hFinite := integrable_finset_sum univ (fun i _ => integrable_finset_sum univ (fun j _ => hTerm i j))
  have hComplex : Integrable (fun freq : ℝ =>
      ((‖spectralJetAmplitude a n u freq‖ ^ 2 : ℝ) : ℂ) * (gaussianSpectralDensity freq : ℂ)) := by
    apply hFinite.congr
    exact ae_of_all _ (fun freq => (spectralJetAmplitude_square_expansion a n u freq).symm)
  have hReal := hComplex.re
  change Integrable (fun freq : ℝ =>
    (((‖spectralJetAmplitude a n u freq‖ ^ 2 : ℝ) : ℂ) * (gaussianSpectralDensity freq : ℂ)).re) at hReal
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hReal

set_option backward.isDefEq.respectTransparency false in
theorem spectralJetAmplitude_square_integral {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (n : ι → ℕ) (u : ι → ℝ) :
    ((∫ freq : ℝ, ‖spectralJetAmplitude a n u freq‖ ^ 2 * gaussianSpectralDensity freq : ℝ) : ℂ) =
      ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (-1 : ℂ) ^ n j * gaussianSpectralJet (n i + n j) (u i - u j) := by
  classical
  have hTerm (i j : ι) : Integrable (fun freq : ℝ => ((a i * a j : ℝ) : ℂ) * (-1 : ℂ) ^ n j *
      gaussianSpectralJetIntegrand (n i + n j) (u i - u j) freq) :=
    (gaussianSpectralJetIntegrand_integrable _ _).const_mul _
  rw [← integral_complex_ofReal]
  have hFun : (fun freq : ℝ => ((‖spectralJetAmplitude a n u freq‖ ^ 2 * gaussianSpectralDensity freq : ℝ) : ℂ)) =
      (fun freq : ℝ => ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (-1 : ℂ) ^ n j *
        gaussianSpectralJetIntegrand (n i + n j) (u i - u j) freq) := by
    funext freq
    rw [Complex.ofReal_mul]
    exact spectralJetAmplitude_square_expansion a n u freq
  rw [hFun, integral_finset_sum _ (fun i _ => integrable_finset_sum univ (fun j _ => hTerm i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hTerm i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul]
  rfl

end KacFiniteMomentLimitSet
