import KacLimitSet2611.GaussianSmallBallSmoothing
import KacLimitSet2611.MatrixGaussianKernelBound

/-! The characteristic function of a finite sum of independent matrix
blocks is the product of the block characteristic functions. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

noncomputable def matrixBlockSum {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin k → Fin d → ℝ) : Fin d → ℝ :=
  ∑ j : Fin k, A j *ᵥ x j

theorem measurable_matrixBlockSum {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) :
    Measurable (matrixBlockSum A) := by
  unfold matrixBlockSum
  exact Finset.measurable_sum _ (fun j _ => (measurable_matrix_mulVec_real (A j)).comp (measurable_pi_apply j))

private theorem finFourierProbe_finset_sum {ι : Type*} {d : ℕ} (t : Fin d → ℝ)
    (X : ι → Fin d → ℝ) (S : Finset ι) :
    finFourierProbe t (∑ j ∈ S,X j)=∏ j ∈ S,finFourierProbe t (X j) := by
  classical
  induction S using Finset.induction with
  | empty => simp [finFourierProbe]
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,finFourierProbe_add,ih]

theorem finFourierTransform_matrixBlockSum {k d : ℕ}
    (ν : Fin k → Measure (Fin d → ℝ)) [∀ i,IsProbabilityMeasure (ν i)]
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ) :
    finFourierTransform (Measure.infinitePi ν) (matrixBlockSum A) t =
      ∏ i : Fin k,finFourierTransform (ν i) (fun z => A i *ᵥ z) t := by
  let μ := Measure.infinitePi ν
  let f (i : Fin k) (z : Fin d → ℝ) := finFourierProbe t (A i *ᵥ z)
  have hm (i : Fin k) : Measurable (f i) :=
    measurable_finFourierProbe.comp (measurable_const.prodMk (measurable_matrix_mulVec_real (A i)))
  have hI : iIndepFun (fun (i : Fin k) (x : Fin k → Fin d → ℝ) => f i (x i)) μ :=
    iIndepFun_infinitePi (P:=ν) (X:=f) hm
  have hsum (x : Fin k → Fin d → ℝ) : finFourierProbe t (matrixBlockSum A x)=∏ i : Fin k,f i (x i) :=
    finFourierProbe_finset_sum t (fun i => A i *ᵥ x i) Finset.univ
  have h := hI.integral_fun_prod_eq_prod_integral
    (fun i => ((hm i).comp (measurable_pi_apply i)).aestronglyMeasurable)
  change (∫ x : Fin k → Fin d → ℝ, ∏ i : Fin k,f i (x i) ∂μ)=
    ∏ i : Fin k,(∫ x : Fin k → Fin d → ℝ, f i (x i) ∂μ) at h
  unfold finFourierTransform
  simp only [hsum]
  rw [show (Measure.infinitePi ν)=μ from rfl,h]
  apply Finset.prod_congr rfl
  intro i _
  have hl : HasLaw (fun x : Fin k → Fin d → ℝ => x i) (ν i) μ :=
    ⟨(measurable_pi_apply i).aemeasurable,Measure.infinitePi_map_eval _ _⟩
  exact hl.integral_comp (hm i).aestronglyMeasurable

end KacLimitSet2611
