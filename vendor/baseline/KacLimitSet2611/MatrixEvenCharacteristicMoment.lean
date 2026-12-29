import KacLimitSet2611.ReplicatedDifferenceCharacteristic
import KacLimitSet2611.ScalarGaussianKernelBound
import KacLimitSet2611.MatrixGaussianKernelBound

/-! The even characteristic-function moment of a matrix block is bounded
by scalar small-ball estimates for the replicated coefficient differences. -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem integral_finFourierTransform_matrix_even_pow_le {m d : ℕ} (hm : 0 < m)
    (ν : Fin d → Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (A : Matrix (Fin d) (Fin d) ℝ) {s r p : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hp : 0 < p) (hp₁ : p≤1)
    (hnorm : ∀ z : Fin d → ℝ, s^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,((A *ᵥ z) j)^2)
    (hν : ∀ j a, (ν j).real (Icc (a-r) (a+r)) ≤ 1-p) :
    (∫ t, ‖finFourierTransform (Measure.infinitePi ν) (fun z => A *ᵥ z) t‖^(2*m)
        ∂standardGaussianFinProduct d) ≤
      ((20/(1-Real.exp (-(1/4:ℝ))))*(1+1/(s*r))/Real.sqrt ((m:ℝ)*p))^d := by
  let μ := Measure.infinitePi ν
  let η (j : Fin d) := replicatedDifferenceMeasure (ν j) m
  letI : ∀ j, IsProbabilityMeasure (η j) := fun j => replicatedDifferenceMeasure_probability (ν j) m
  let μR := Measure.infinitePi η
  let X (x : Fin d → ℝ) := A *ᵥ x
  let γ := standardGaussianFinProduct d
  let b := 5/Real.sqrt ((m:ℝ)*p)
  let τ := s⁻¹
  let B := (20/(1-Real.exp (-(1/4:ℝ))))*(1+1/(s*r))/Real.sqrt ((m:ℝ)*p)
  have hm₀ : 0 < (m:ℝ)*p := mul_pos (Nat.cast_pos.mpr hm) hp
  have hτ : 0 < τ := inv_pos.mpr hs
  have hb : 0≤b := by unfold b; positivity
  have he (t : Fin d → ℝ) :
      Complex.ofReal (‖finFourierTransform μ X t‖^(2*m))=finFourierTransform μR X t := by
    change Complex.ofReal (‖finFourierTransform (Measure.infinitePi ν) (fun z => A *ᵥ z) t‖^(2*m))=
      finFourierTransform (Measure.infinitePi η) (fun z => A *ᵥ z) t
    rw [finFourierTransform_matrix_mulVec,finFourierTransform_matrix_mulVec]
    simp only [η,charFun_replicatedDifferenceMeasure,norm_prod]
    rw [←Finset.prod_pow,Complex.ofReal_prod]
  have hMain :
      (∫ t, ‖finFourierTransform μ X t‖^(2*m) ∂γ) =
        (∫ z, Real.exp (-(∑ j : Fin d,(X z j)^2)/2) ∂μR) := by
    apply Complex.ofReal_injective
    calc
      _ = ∫ t, Complex.ofReal (‖finFourierTransform μ X t‖^(2*m)) ∂γ := integral_ofReal.symm
      _ = _ := by
        simp only [he]
        exact integral_finFourierTransform_standardGaussian (μ:=μR) (measurable_matrix_mulVec_real A)
  have hscalar (j : Fin d) :
      (∫ x, Real.exp (-(s*x)^2/2) ∂η j) ≤ B := by
    have hL (w : ℝ) (hw : 0≤w) : (η j).real (Icc (-τ*w) (τ*w))≤b*(1+(τ/r)*w) := by
      have h := measureReal_replicatedDifference_mem_interval_le hm hr hp hp₁ (hν j) (-τ*w)
        (2*τ*w) (by positivity)
      rw [show -τ*w+2*τ*w=τ*w by ring] at h
      refine h.trans_eq ?_
      unfold b
      ring
    have h := integral_gaussian_kernel_le_of_linear_small_ball hτ hb (div_nonneg hτ.le hr.le) hL
    have he' (x : ℝ) : x/τ=s*x := by unfold τ; rw [div_inv_eq_mul,mul_comm]
    simp only [he'] at h
    refine h.trans_eq ?_
    have he : τ/r=1/(s*r) := by unfold τ; rw [one_div,mul_inv,div_eq_mul_inv]
    unfold B b
    rw [he]
    ring
  change (∫ t, ‖finFourierTransform μ X t‖^(2*m) ∂γ) ≤ B^d
  rw [hMain]
  have h := integral_matrix_gaussian_kernel_le_prod η A s hnorm
  refine h.trans ?_
  refine (Finset.prod_le_prod (fun i _ => integral_nonneg (fun x => (Real.exp_pos _).le))
    (fun i _ => hscalar i)).trans_eq ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end KacLimitSet2611
