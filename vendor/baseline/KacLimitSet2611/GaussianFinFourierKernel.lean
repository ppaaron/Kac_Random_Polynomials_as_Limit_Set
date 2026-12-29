import Mathlib

/-! Fourier's identity for the standard Gaussian smoothing kernel, in
finite real coordinates and every finite dimension. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def standardGaussianFinProduct (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.infinitePi (fun _ : Fin d => gaussianReal 0 1)

instance standardGaussianFinProduct_probability (d : ℕ) :
    IsProbabilityMeasure (standardGaussianFinProduct d) := by
  unfold standardGaussianFinProduct
  infer_instance

theorem integral_standardGaussianFin_exp_dot {d : ℕ} (v : Fin d → ℝ) :
    (∫ g : Fin d → ℝ, Complex.exp (((∑ j : Fin d,v j*g j):ℝ)*Complex.I)
      ∂standardGaussianFinProduct d) = (Real.exp (-(∑ j : Fin d,(v j)^2)/2):ℝ) := by
  let μ := standardGaussianFinProduct d
  let f (j : Fin d) (x : ℝ) := Complex.exp (((v j*x:ℝ):ℂ)*Complex.I)
  have hm (j : Fin d) : Measurable (f j) := by unfold f; fun_prop
  have hI : iIndepFun (fun (j : Fin d) (g : Fin d → ℝ) => f j (g j)) μ :=
    iIndepFun_infinitePi (P:=fun _ => gaussianReal 0 1) (X:=f) hm
  have he (g : Fin d → ℝ) :
      Complex.exp (((∑ j : Fin d,v j*g j):ℝ)*Complex.I)=∏ j : Fin d,f j (g j) := by
    simp only [f,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  have hcomp (j : Fin d) : (∫ g : Fin d → ℝ, f j (g j) ∂μ) =
      Complex.exp (-(↑(v j):ℂ)^2/2) := by
    have hp : HasLaw (fun g : Fin d → ℝ => g j) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ _⟩
    have h := hp.integral_comp (hm j).aestronglyMeasurable
    change (∫ g : Fin d → ℝ, f j (g j) ∂μ)=(∫ g, f j g ∂gaussianReal 0 1) at h
    rw [h]
    unfold f
    simp only [Complex.ofReal_mul]
    rw [←charFun_apply_real,charFun_gaussianReal]
    norm_num [sub_eq_add_neg]
    congr 1
    ring
  simp_rw [he]
  change (∫ g : Fin d → ℝ, ∏ j : Fin d, f j (g j) ∂μ)=_
  have h := hI.integral_fun_prod_eq_prod_integral
    (fun j => ((hm j).comp (measurable_pi_apply j)).aestronglyMeasurable)
  change (∫ g : Fin d → ℝ, ∏ j : Fin d, f j (g j) ∂μ)=
    ∏ j : Fin d, (∫ g : Fin d → ℝ, f j (g j) ∂μ) at h
  rw [h]
  simp_rw [hcomp]
  rw [←Complex.exp_sum,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,
    Complex.ofReal_sum]
  congr 1
  simp only [Complex.ofReal_pow,neg_div,Finset.sum_neg_distrib,Finset.sum_div]

end KacLimitSet2611
