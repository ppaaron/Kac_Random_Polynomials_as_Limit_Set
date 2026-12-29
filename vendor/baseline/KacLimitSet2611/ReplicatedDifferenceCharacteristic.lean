import KacLimitSet2611.GaussianSmallBallSmoothing
import KacLimitSet2611.ReplicatedDifferenceIntervalBound

/-! Characteristic functions factor under independent coordinates.
Replicating centered differences yields an even power of the original modulus. -/
open MeasureTheory ProbabilityTheory Complex Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem finFourierTransform_infinitePi_id {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j,IsProbabilityMeasure (ν j)] (v : Fin d → ℝ) :
    finFourierTransform (Measure.infinitePi ν) id v=∏ j : Fin d,charFun (ν j) (v j) := by
  let μ := Measure.infinitePi ν
  let f (j : Fin d) (x : ℝ) := Complex.exp (((v j*x:ℝ):ℂ)*Complex.I)
  have hm (j : Fin d) : Measurable (f j) := by unfold f; fun_prop
  have hI : iIndepFun (fun (j : Fin d) (g : Fin d → ℝ) => f j (g j)) μ :=
    iIndepFun_infinitePi (P:=ν) (X:=f) hm
  have he (g : Fin d → ℝ) : finFourierProbe v g=∏ j : Fin d,f j (g j) := by
    simp only [finFourierProbe,f,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  have hcomp (j : Fin d) : (∫ g : Fin d → ℝ, f j (g j) ∂μ) = charFun (ν j) (v j) := by
    have hp : HasLaw (fun g : Fin d → ℝ => g j) (ν j) μ :=
      ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ _⟩
    have h := hp.integral_comp (hm j).aestronglyMeasurable
    change (∫ g : Fin d → ℝ, f j (g j) ∂μ)=(∫ g, f j g ∂ν j) at h
    rw [h,charFun_apply_real]
    simp only [f,Complex.ofReal_mul]
  unfold finFourierTransform
  simp only [id_eq,he]
  change (∫ g : Fin d → ℝ, ∏ j : Fin d, f j (g j) ∂μ)=_
  have h := hI.integral_fun_prod_eq_prod_integral
    (fun j => ((hm j).comp (measurable_pi_apply j)).aestronglyMeasurable)
  change (∫ g : Fin d → ℝ, ∏ j : Fin d, f j (g j) ∂μ)=
    ∏ j : Fin d, (∫ g : Fin d → ℝ, f j (g j) ∂μ) at h
  rw [h]
  simp only [hcomp]

theorem charFun_coefficientDifferenceMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν] (v : ℝ) :
    charFun (coefficientDifferenceMeasure ν) v = ((‖charFun ν v‖^2:ℝ):ℂ) := by
  let f (z : ℝ×ℝ) := z.1-z.2
  have hm : Measurable f := measurable_fst.sub measurable_snd
  rw [charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((v:ℂ)*(x:ℂ)*Complex.I) ∂(ν.prod ν).map f)=_
  rw [integral_map hm.aemeasurable (by fun_prop)]
  have hf (z : ℝ×ℝ) :
      Complex.exp ((v:ℂ)*(f z:ℂ)*Complex.I) =
        Complex.exp ((v:ℂ)*(z.1:ℂ)*Complex.I)*Complex.exp ((-v:ℝ)*(z.2:ℂ)*Complex.I) := by
    rw [←Complex.exp_add]
    congr 1
    simp only [f,Complex.ofReal_sub,Complex.ofReal_neg]
    ring
  simp_rw [hf]
  calc
    _ = (∫ x : ℝ, Complex.exp ((v:ℂ)*(x:ℂ)*Complex.I) ∂ν)*
          (∫ x : ℝ, Complex.exp ((-v:ℝ)*(x:ℂ)*Complex.I) ∂ν) :=
      integral_prod_mul (fun x : ℝ => Complex.exp ((v:ℂ)*(x:ℂ)*Complex.I))
        (fun x : ℝ => Complex.exp ((-v:ℝ)*(x:ℂ)*Complex.I))
    _ = _ := by
      rw [←charFun_apply_real,←charFun_apply_real,charFun_neg]
      simpa only [Complex.ofReal_pow] using Complex.mul_conj' (charFun ν v)

theorem charFun_replicatedDifferenceMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (m : ℕ) (v : ℝ) :
    charFun (replicatedDifferenceMeasure ν m) v = ((‖charFun ν v‖^(2*m):ℝ):ℂ) := by
  letI : IsProbabilityMeasure (coefficientDifferenceMeasure ν) := coefficientDifferenceMeasure_probability ν
  let μ := Measure.infinitePi (fun _ : Fin m => coefficientDifferenceMeasure ν)
  let X (x : Fin m → ℝ) := ∑ j : Fin m,x j
  have hX : Measurable X := Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
  rw [charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((v:ℂ)*(x:ℂ)*Complex.I) ∂μ.map X)=_
  rw [integral_map hX.aemeasurable (by fun_prop)]
  have he (x : Fin m → ℝ) :
      Complex.exp ((v:ℂ)*(X x:ℂ)*Complex.I)=finFourierProbe (fun _ => v) x := by
    unfold X finFourierProbe
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  simp_rw [he]
  change finFourierTransform μ id (fun _ => v)=_
  rw [finFourierTransform_infinitePi_id]
  simp only [charFun_coefficientDifferenceMeasure,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Complex.ofReal_pow,←pow_mul]

theorem finFourierTransform_matrix_mulVec {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j,IsProbabilityMeasure (ν j)] (A : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ) :
    finFourierTransform (Measure.infinitePi ν) (fun z => A *ᵥ z) t =
      ∏ j : Fin d,charFun (ν j) ((A.transpose *ᵥ t) j) := by
  have he (z : Fin d → ℝ) : finFourierProbe t (A *ᵥ z)=finFourierProbe (A.transpose *ᵥ t) z := by
    unfold finFourierProbe
    change Complex.exp (↑(t ⬝ᵥ (A *ᵥ z))*Complex.I)=Complex.exp (↑((A.transpose *ᵥ t) ⬝ᵥ z)*Complex.I)
    rw [dotProduct_mulVec,mulVec_transpose]
  unfold finFourierTransform
  simp_rw [he]
  exact finFourierTransform_infinitePi_id ν (A.transpose *ᵥ t)

end KacLimitSet2611
