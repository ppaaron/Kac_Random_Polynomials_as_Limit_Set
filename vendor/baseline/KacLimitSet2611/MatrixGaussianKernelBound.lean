import Mathlib

/-! With a lower squared-norm bound, a matrix Gaussian kernel is
dominated by a product of scalar Gaussian kernels. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem measurable_matrix_mulVec_real {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun z : Fin d → ℝ => A *ᵥ z) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun z : Fin d → ℝ => ∑ j : Fin d, A i j*z j)
  exact Finset.measurable_sum _ (fun j _ =>
    (show Measurable (fun _ : Fin d → ℝ => A i j) from measurable_const).mul (measurable_pi_apply j))

theorem integral_matrix_gaussian_kernel_le_prod {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j,IsProbabilityMeasure (ν j)] (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (h : ∀ z : Fin d → ℝ, s^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,((A *ᵥ z) j)^2) :
    (∫ z,Real.exp (-(∑ j : Fin d,((A *ᵥ z) j)^2)/2) ∂Measure.infinitePi ν) ≤
      ∏ j : Fin d, (∫ x, Real.exp (-(s*x)^2/2) ∂ν j) := by
  let μ := Measure.infinitePi ν
  let f (x : ℝ) := Real.exp (-(s*x)^2/2)
  let F (z : Fin d → ℝ) := Real.exp (-(∑ j : Fin d,((A *ᵥ z) j)^2)/2)
  let G (z : Fin d → ℝ) := ∏ j : Fin d,f (z j)
  have hf : Measurable f := by unfold f; fun_prop
  have hfm : Measurable F := by
    unfold F
    exact (((Finset.measurable_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp (measurable_matrix_mulVec_real A)).pow_const 2)).neg).div_const 2).exp
  have hgm : Measurable G :=
    Finset.measurable_prod _ (fun j _ => hf.comp (measurable_pi_apply j))
  have hG (z : Fin d → ℝ) : G z=Real.exp (-(s^2*(∑ j : Fin d,(z j)^2))/2) := by
    unfold G f
    rw [←Real.exp_sum]
    congr 1
    simp only [mul_pow,neg_div]
    rw [Finset.sum_neg_distrib,←Finset.sum_div,←Finset.mul_sum]
  have hF (z : Fin d → ℝ) : 0≤F z ∧ F z≤1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by
      have hh : 0≤∑ j : Fin d,((A *ᵥ z) j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith only [hh])⟩
  have hGn (z : Fin d → ℝ) : 0≤G z ∧ G z≤1 := by
    rw [hG]
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by
      have hh := mul_nonneg (sq_nonneg s)
        (Finset.sum_nonneg (s:=Finset.univ) (fun j (_ : j∈Finset.univ) => sq_nonneg (z j)))
      linarith only [hh])⟩
  have hInt {H : (Fin d → ℝ) → ℝ} (hm : Measurable H) (hn : ∀ z,0≤H z ∧ H z≤1) :
      Integrable H μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hn z).1]; exact (hn z).2))
  have hle : (∫ z,F z ∂μ) ≤ ∫ z,G z ∂μ := by
    apply integral_mono (hInt hfm hF) (hInt hgm hGn)
    intro z
    rw [hG]
    apply Real.exp_le_exp.mpr
    linarith only [h z]
  refine hle.trans_eq ?_
  have hI' : iIndepFun (fun (j : Fin d) (z : Fin d → ℝ) => f (z j)) μ :=
    iIndepFun_infinitePi (P:=ν) (X:=fun _ => f) (fun _ => hf)
  have he := hI'.integral_fun_prod_eq_prod_integral
    (fun j => (hf.comp (measurable_pi_apply j)).aestronglyMeasurable)
  change (∫ z,G z ∂μ)=∏ j : Fin d,(∫ z : Fin d → ℝ, f (z j) ∂μ) at he
  rw [he]
  apply Finset.prod_congr rfl
  intro j _
  have hj : HasLaw (fun z : Fin d → ℝ => z j) (ν j) μ :=
    ⟨(measurable_pi_apply j).aemeasurable,Measure.infinitePi_map_eval ν j⟩
  exact hj.integral_comp hf.aestronglyMeasurable

end KacLimitSet2611
