import KacFiniteMomentLimitSet.ComplexEulerAlgebra
import KacFiniteMomentLimitSet.WeightedRolleFiniteness
import KacFiniteMomentLimitSet.RealEulerRootLoss
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

open Polynomial Set Finset Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def eulerAnnihilator (r : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  ∏ j ∈ range k, (X - C (r j))

theorem eulerAnnihilator_monic (r : ℕ → ℝ) (k : ℕ) : (eulerAnnihilator r k).Monic :=
  Polynomial.monic_prod_X_sub_C r (range k)

theorem eulerAnnihilator_degree (r : ℕ → ℝ) (k : ℕ) : (eulerAnnihilator r k).natDegree = k := by
  unfold eulerAnnihilator
  rw [Polynomial.natDegree_prod_of_monic (s := range k) (f := fun j => (X - C (r j) : ℝ[X]))
    (fun j _ => monic_X_sub_C (r j))]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem eulerAnnihilator_succ (r : ℕ → ℝ) (k : ℕ) :
    eulerAnnihilator r (k + 1) = eulerAnnihilator r k * (X - C (r k)) :=
  Finset.prod_range_succ _ _

theorem complex_deriv_real_of_locally_real {f : ℂ → ℂ} {u : ℝ}
    (hf : DifferentiableAt ℂ f (u : ℂ))
    (hReal : ∀ᶠ t : ℝ in 𝓝 u, (f (t : ℂ)).im = 0) : (deriv f (u : ℂ)).im = 0 := by
  have he : (fun t : ℝ => f (t : ℂ)) =ᶠ[𝓝 u] (fun t : ℝ => ((f (t : ℂ)).re : ℂ)) := by
    filter_upwards [hReal] with t ht
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using ht)
  have hd := hf.hasDerivAt.comp_ofReal
  have hd' := hf.hasDerivAt.real_of_complex.ofReal_comp
  have hUnique := (hd.congr_of_eventuallyEq he.symm).unique hd'
  exact congrArg Complex.im hUnique |>.trans (Complex.ofReal_im _)

theorem complexTanhEulerIteration_real (j : ℕ) {f : ℂ → ℂ}
    (hf : ∀ u : ℝ, 0 < u → AnalyticAt ℂ f (u : ℂ))
    (hReal : ∀ u : ℝ, 0 < u → (f (u : ℂ)).im = 0) :
    ∀ u : ℝ, 0 < u → (complexTanhEulerIteration j f (u : ℂ)).im = 0 := by
  induction j with
  | zero => exact hReal
  | succ j ih =>
    intro u hu
    have hc : Complex.cosh (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
    have hLocal : ∀ᶠ t : ℝ in 𝓝 u, (complexTanhEulerIteration j f (t : ℂ)).im = 0 := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      exact ih t ht
    have hDeriv := complex_deriv_real_of_locally_real
      (complexTanhEulerIteration_analytic j (hf u hu) hc).differentiableAt hLocal
    simp only [complexTanhEulerIteration, ← Complex.ofReal_tanh, ← Complex.ofReal_cosh,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_im,
      hDeriv, mul_zero, zero_mul, add_zero]

theorem complexPolynomialTanhEuler_real (k : ℕ) (P : ℝ[X]) {f : ℂ → ℂ}
    (hf : ∀ u : ℝ, 0 < u → AnalyticAt ℂ f (u : ℂ))
    (hReal : ∀ u : ℝ, 0 < u → (f (u : ℂ)).im = 0) {u : ℝ} (hu : 0 < u) :
    (complexPolynomialTanhEuler k P f (u : ℂ)).im = 0 := by
  simp only [complexPolynomialTanhEuler, Complex.im_sum, Complex.mul_im, Complex.ofReal_im,
    complexTanhEulerIteration_real _ hf hReal u hu, mul_zero, zero_mul, add_zero, sum_const_zero]

theorem real_part_polynomialEuler_factor {k : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ k)
    (r : ℝ) {f : ℂ → ℂ} {u : ℝ} (hf : AnalyticAt ℂ f (u : ℂ)) :
    (complexPolynomialTanhEuler (k + 1) (P * (X - C r)) f (u : ℂ)).re =
      realTanhEulerDelete r (fun t => (complexPolynomialTanhEuler k P f (t : ℂ)).re) u := by
  have hc : Complex.cosh (u : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  have hDeriv := (complexPolynomialTanhEuler_analytic k P hf hc).differentiableAt.hasDerivAt.real_of_complex
  rw [complexPolynomialTanhEuler_mul_factor hP r hf hc]
  dsimp only [realTanhEulerDelete]
  rw [hDeriv.deriv]
  simp only [Complex.sub_re, ← Complex.ofReal_tanh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem polynomialEuler_distinct_root_loss (r : ℕ → ℝ) (k : ℕ) {f : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hf : ∀ u : ℝ, 0 < u → AnalyticAt ℂ f (u : ℂ))
    (hReal : ∀ u : ℝ, 0 < u → (f (u : ℂ)).im = 0)
    (hFinal : {u | u ∈ Icc a b ∧ complexPolynomialTanhEuler k (eulerAnnihilator r k) f (u : ℂ) = 0}.Finite) :
    {u | u ∈ Icc a b ∧ f (u : ℂ) = 0}.Finite ∧
      {u | u ∈ Icc a b ∧ f (u : ℂ) = 0}.ncard ≤
        {u | u ∈ Icc a b ∧ complexPolynomialTanhEuler k (eulerAnnihilator r k) f (u : ℂ) = 0}.ncard + k := by
  let F (j : ℕ) (u : ℝ) := (complexPolynomialTanhEuler j (eulerAnnihilator r j) f (u : ℂ)).re
  have hEq (j : ℕ) : {u | u ∈ Icc a b ∧ F j u = 0} =
      {u | u ∈ Icc a b ∧ complexPolynomialTanhEuler j (eulerAnnihilator r j) f (u : ℂ) = 0} := by
    ext u
    constructor
    · rintro ⟨hu, hz⟩
      exact ⟨hu, Complex.ext hz (complexPolynomialTanhEuler_real j _ hf hReal (ha.trans_le hu.1))⟩
    · rintro ⟨hu, hz⟩
      exact ⟨hu, by dsimp only [F]; rw [hz]; rfl⟩
  have hDiff (j : ℕ) (u : ℝ) (hu : u ∈ Icc a b) : DifferentiableAt ℝ (F j) u := by
    have hc : Complex.cosh (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
    exact (complexPolynomialTanhEuler_analytic j _ (hf u (ha.trans_le hu.1)) hc).differentiableAt.hasDerivAt.real_of_complex.differentiableAt
  have hStep (j : ℕ) (u : ℝ) (hu : u ∈ Icc a b) :
      realTanhEulerDelete (r j) (F j) u = F (j + 1) u := by
    dsimp only [F]
    rw [eulerAnnihilator_succ, real_part_polynomialEuler_factor
      (by rw [eulerAnnihilator_degree]) (r j) (hf u (ha.trans_le hu.1))]
  have hBound := iterated_first_order_finite_and_root_loss F
    (fun j u => tanhEulerIntegratingFactor (r j) u)
    (fun j u => tanhEulerDerivativeMultiplier (r j) u)
    (k := k) (by rw [hEq k]; exact hFinal)
    (fun j _ u hu => by
      have h := hasDerivAt_tanhEulerIntegratingFactor_mul (r j) (ha.trans_le hu.1) (hDiff j u hu)
      rw [hStep j u hu] at h
      exact h)
    (fun j _ u hu => (tanhEulerDerivativeMultiplier_positive (r j) (ha.trans_le hu.1)).ne')
  have hStart : {u | u ∈ Icc a b ∧ F 0 u = 0} = {u | u ∈ Icc a b ∧ f (u : ℂ) = 0} := by
    rw [hEq 0]
    simp only [eulerAnnihilator, Finset.range_zero, Finset.prod_empty, complexPolynomialTanhEuler,
      Nat.zero_add, sum_range_one, coeff_one_zero, Complex.ofReal_one, complexTanhEulerIteration, one_mul]
  exact ⟨by rw [← hStart]; exact hBound.1 0 (Nat.zero_le _), by
    rw [← hStart, ← hEq k]
    exact hBound.2⟩

end KacFiniteMomentLimitSet
