import KacChapterSeven.TruncatedBernstein
import KacChapterSeven.TruncatedTable

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def rowSum (b c : Path) (r : ℕ → ℕ) (s : Finset ℕ) (w : MarkTable) :=
  ∑ j ∈ s, c j*truncatedCoeff b (r j) (w j)

def rowMean (m b c : Path) (r : ℕ → ℕ) (s : Finset ℕ) :=
  ∑ j ∈ s, c j*truncatedMean m b (r j)

def rowVariance (m b : Path) (r : ℕ → ℕ) (s : Finset ℕ) :=
  ∑ j ∈ s, prefixSD m b (r j)^2

theorem row_laplace {m b : Path} (hm : ∀ i, 2 ≤ m i)
    {c : Path} (hc : ∀ j, |c j| = 1) (r : ℕ → ℕ) (s : Finset ℕ) {t : ℝ}
    (ht : ∀ j ∈ s, ∀ i < r j, |t| * (2*|b i|) ≤ 1) :
    Integrable (fun w => Real.exp (t*rowSum b c r s w)) (tableLaw m) ∧
    mgf (rowSum b c r s) (tableLaw m) t ≤
      Real.exp (t*rowMean m b c r s+3*t^2*rowVariance m b r s) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  letI := table_probability hm
  let X (j : ℕ) (w : MarkTable) := c j*truncatedCoeff b (r j) (w j)
  have hX (j : ℕ) : Measurable (X j) :=
    measurable_const.mul ((truncatedCoeff_meas _ _).comp (measurable_pi_apply j))
  have hi : iIndepFun X (tableLaw m) :=
    iIndepFun_infinitePi (P:=fun _ => markSpaceLaw m)
      (X:=fun j w => c j*truncatedCoeff b (r j) w)
      (fun _ => measurable_const.mul (truncatedCoeff_meas _ _))
  have hP (j : ℕ) : MeasurePreserving (fun w : MarkTable => w j) (tableLaw m) (markSpaceLaw m) :=
    measurePreserving_eval_infinitePi _ j
  have hZ (j : ℕ) (hj : j ∈ s) := truncated_exp_moment (b:=b) (t:=c j*t) hm (r j)
    (fun i hi => by rw [abs_mul,hc,one_mul]; exact ht j hj i hi)
  have hint (j : ℕ) (hj : j ∈ s) : Integrable (fun w => Real.exp (t*X j w)) (tableLaw m) := by
    simp only [X,←mul_assoc,mul_comm t (c j)]
    exact (hP j).integrable_comp_of_integrable (hZ j hj).1
  have hmg (j : ℕ) (hj : j ∈ s) :
      mgf (X j) (tableLaw m) t ≤
      Real.exp (t*(c j*truncatedMean m b (r j))+3*t^2*prefixSD m b (r j)^2) := by
    have he := mgf_map (μ:=tableLaw m) (X:=truncatedCoeff b (r j)) (t:=c j*t) (hP j).measurable.aemeasurable
      (by have := truncatedCoeff_meas b (r j); fun_prop)
    rw [(hP j).map_eq] at he
    have hc' : c j^2 = 1 := by rw [←sq_abs,hc,one_pow]
    unfold X
    rw [mgf_const_mul]
    change mgf (truncatedCoeff b (r j) ∘ (fun w : MarkTable => w j)) _ _ ≤ _
    rw [←he]
    apply (hZ j hj).2.trans
    rw [mul_pow,hc',one_mul,mul_comm (c j) t,mul_assoc]
  rw [show rowSum b c r s = ∑ j ∈ s, X j from funext fun w => (Finset.sum_apply w s X).symm]
  refine ⟨hi.integrable_exp_mul_sum hX hint,?_⟩
  rw [hi.mgf_sum hX,rowMean,rowVariance,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
    Real.exp_sum]
  exact Finset.prod_le_prod (fun j hj => (mgf_pos (hint j hj)).le) hmg

end KacChapterSeven
