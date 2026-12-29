import KacFiniteMomentLimitSet.ComplexEulerEigenfunctions
import KacFiniteMomentLimitSet.ComplexRealEulerRootLoss
import KacFiniteMomentLimitSet.SparseComplexInterpolation
import KacFiniteMomentLimitSet.FilteredComplexJetRepresentation

set_option autoImplicit false

open Polynomial Finset Filter Set MeasureTheory KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def sparseExponentSequence {k : ℕ} (n : Fin k → ℕ) (j : ℕ) : ℝ :=
  if hj : j < k then (n ⟨j, hj⟩ : ℝ) else 0

noncomputable def sparseAnnihilator {k : ℕ} (n : Fin k → ℕ) : ℝ[X] :=
  eulerAnnihilator (sparseExponentSequence n) k

theorem sparseAnnihilator_nonzero {k : ℕ} (n : Fin k → ℕ) : sparseAnnihilator n ≠ 0 :=
  (eulerAnnihilator_monic _ _).ne_zero

theorem sparseAnnihilator_degree {k : ℕ} (n : Fin k → ℕ) : (sparseAnnihilator n).natDegree = k :=
  eulerAnnihilator_degree _ _

theorem sparseAnnihilator_eval {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    (sparseAnnihilator n).eval (n i : ℝ) = 0 := by
  unfold sparseAnnihilator eulerAnnihilator
  rw [eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt)
  simp only [eval_sub, eval_X, eval_C, sparseExponentSequence, dif_pos i.isLt, sub_self]

theorem complexPolynomialTanhEuler_congr (k : ℕ) (P : ℝ[X]) {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) : complexPolynomialTanhEuler k P f z = complexPolynomialTanhEuler k P g z := by
  apply sum_congr rfl
  intro j _
  rw [(complexTanhEulerIteration_congr h j).eq_of_nhds]

theorem sparseComplexTanhProfile_analytic {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ)
    {z : ℂ} (hc : Complex.cosh z ≠ 0) : AnalyticAt ℂ (sparseComplexTanhProfile c n) z := by
  have hTanh : AnalyticAt ℂ Complex.tanh z := Complex.analyticAt_sinh.div Complex.analyticAt_cosh hc
  exact (Complex.analyticAt_cosh.inv hc).mul
    (univ.analyticAt_fun_sum (fun i _ => analyticAt_const.mul (hTanh.pow (n i))))

theorem sparseAnnihilator_eliminates_profile {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ)
    {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler k (sparseAnnihilator n)
      (fun w => Complex.cosh w * sparseComplexTanhProfile c n w) z = 0 := by
  have he : (fun w => Complex.cosh w * sparseComplexTanhProfile c n w) =ᶠ[𝓝 z]
      (fun w => ∑ i, (c i : ℂ) * Complex.tanh w ^ n i) := by
    filter_upwards [Complex.continuous_cosh.continuousAt.eventually_ne hc] with w hw
    dsimp only [sparseComplexTanhProfile]
    rw [mul_inv_cancel_left₀ hw]
  rw [complexPolynomialTanhEuler_congr k (sparseAnnihilator n) he]
  exact complexPolynomialTanhEuler_sparse_sum _ (sparseAnnihilator_degree n).le c n
    (sparseAnnihilator_eval n) hc

theorem sparse_filtered_gaussian_identity_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ k : ℕ, ∀ c : Fin k → ℝ, ∀ n : Fin k → ℕ,
      ∀ H : ℂ → ℂ, ∀ z : ℂ, 0 < z.re → |z.im| < 1 / 4 → AnalyticAt ℂ H z →
        complexPolynomialTanhEuler k (sparseAnnihilator n)
          (fun w => Complex.cosh w *
            (gaussianComplexSechSeries sample w + sparseComplexTanhProfile c n w + H w)) z /
              Complex.sqrt (filteredComplexVariance (sparseAnnihilator n) z) =
                filteredGaussianComplexProcess (sparseAnnihilator n) sample z +
                  filteredJetPerturbation k (sparseAnnihilator n) H z := by
  filter_upwards [filteredGaussianComplexProcess_eq_Euler_ae, gaussianComplexSechSeries_analytic_ae]
    with sample hGaussian hAnalytic
  intro k c n H z hRe hIm hH
  have hc := complex_cosh_strip_ne_zero hRe.le hIm.le
  have hG : AnalyticAt ℂ (fun w => Complex.cosh w * gaussianComplexSechSeries sample w) z :=
    Complex.analyticAt_cosh.mul (hAnalytic z hRe.le hIm.le)
  have hS : AnalyticAt ℂ (fun w => Complex.cosh w * sparseComplexTanhProfile c n w) z :=
    Complex.analyticAt_cosh.mul (sparseComplexTanhProfile_analytic c n hc)
  have hCH : AnalyticAt ℂ (fun w => Complex.cosh w * H w) z := Complex.analyticAt_cosh.mul hH
  have he : (fun w => Complex.cosh w *
      (gaussianComplexSechSeries sample w + sparseComplexTanhProfile c n w + H w)) =
        ((fun w => Complex.cosh w * gaussianComplexSechSeries sample w) +
          (fun w => Complex.cosh w * sparseComplexTanhProfile c n w)) +
            (fun w => Complex.cosh w * H w) := by
    funext w
    dsimp only [Pi.add_apply]
    ring
  rw [he, complexPolynomialTanhEuler_add_function k _ (hG.add hS) hCH hc,
    complexPolynomialTanhEuler_add_function k _ hG hS hc,
    sparseAnnihilator_eliminates_profile c n hc, add_zero, add_div,
    ← hGaussian k _ (sparseAnnihilator_degree n).le z hRe hIm,
    ← filteredJetPerturbation_eq_polynomialEuler k _ hH hc]

end KacFiniteMomentLimitSet
