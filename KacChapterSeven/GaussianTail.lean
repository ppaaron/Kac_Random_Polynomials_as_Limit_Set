import KacChapterSeven.Escape
import KacChapterSeven.SeriesProjection

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem normal_second : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have he := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num))] at he
  simpa only [id_eq,Pi.pow_apply,integral_id_gaussianReal,zero_pow (by norm_num : 2 ≠ 0),
    sub_zero,NNReal.coe_one] using he

theorem gaussian_scaled_second (m : ℕ) (hm : 0 < m) :
    Integrable (fun x : ℝ => x^2) (scaledSumLaw (gaussianReal 0 1) m) ∧
    (∫ x : ℝ, x^2 ∂scaledSumLaw (gaussianReal 0 1) m) = 1 := by
  let X (i : ℕ) (ω : ℕ → ℝ) := ω i
  let P := iidCoefficientMeasure (gaussianReal 0 1)
  have hp (i : ℕ) : MeasurePreserving (X i) P (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 1) i
  have hi : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hw (i : ℕ) : MemLp (X i) 2 P :=
    (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)).comp_measurePreserving (hp i)
  have hx0 (i : ℕ) : (∫ ω, X i ω ∂P) = 0 := by
    have he := (hp i).map_eq
    simpa only [he,integral_id_gaussianReal] using
      (integral_map (hp i).measurable.aemeasurable
        (show AEStronglyMeasurable (fun x : ℝ => x) (P.map (X i)) from by fun_prop)).symm
  have hx2 (i : ℕ) : (∫ ω, X i ω ^ 2 ∂P) = 1 := by
    simpa only [(hp i).map_eq,normal_second] using
      (integral_map (hp i).measurable.aemeasurable
        (show AEStronglyMeasurable (fun x : ℝ => x^2) (P.map (X i)) from by fun_prop)).symm
  unfold scaledSumLaw
  rw [integrable_map_measure (by fun_prop) (measurable_scaledSum m).aemeasurable,
    integral_map (measurable_scaledSum m).aemeasurable (by fun_prop)]
  refine ⟨((memLp_finset_sum (Finset.range m) fun i _ => hw i).const_mul (√m)⁻¹).integrable_sq,?_⟩
  have he := finite_projection hi hw (Finset.range m) (fun i _ => hx0 i)
  simp only [X,P,hx2,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at he
  simp only [scaledSum,mul_pow,integral_const_mul,he]
  rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem gaussian_scaled_tail {m : ℕ} (hm : 0 < m) {R : ℝ} (hr : 0 < R) :
    (scaledSumLaw (gaussianReal 0 1) m).real {x | R < |x|} ≤ 1/R^2 := by
  let P := scaledSumLaw (gaussianReal 0 1) m
  letI := scaledSum_probability (gaussianReal 0 1) m
  have hs : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_id.abs
  obtain ⟨hi,he⟩ := gaussian_scaled_second m hm
  rw [le_div_iff₀ (by positivity),← smul_eq_mul,← integral_indicator_const _ hs]
  apply le_trans _ he.le
  apply integral_mono ((integrable_const _).indicator hs) hi
  intro x
  by_cases h : R < |x|
  · rw [indicator_of_mem (show x ∈ {y : ℝ | R < |y|} from h)]
    simpa only [sq_abs] using pow_le_pow_left₀ hr.le h.le 2
  · rw [indicator_of_notMem (show x ∉ {y : ℝ | R < |y|} from h)]
    exact sq_nonneg _

end KacChapterSeven
