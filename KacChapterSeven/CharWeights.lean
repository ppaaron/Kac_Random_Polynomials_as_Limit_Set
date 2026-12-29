import KacChapterSeven.CharProduct

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def vectorSum (v : ℕ → E) (S : Finset ℕ) (w : ℕ → ℝ) := ∑ i ∈ S, w i • v i

theorem vectorSum_meas (v : ℕ → E) (S : Finset ℕ) : Measurable (vectorSum v S) := by
  unfold vectorSum
  fun_prop

theorem char_linear (ν : Measure ℝ) (x t : E) :
    charFun (ν.map fun y => y • x) t = charFun ν ⟪x,t⟫ := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply_real]
  apply integral_congr_ae
  filter_upwards with y
  rw [real_inner_smul_left,mul_comm y,Complex.ofReal_mul]

theorem char_vectorSum (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℕ → E)
    (S : Finset ℕ) (t : E) :
    charFun ((iidCoefficientMeasure ν).map (vectorSum v S)) t =
      ∏ i ∈ S, charFun ν ⟪v i,t⟫ := by
  let X (i : ℕ) (w : ℕ → ℝ) := w i • v i
  have hi : iIndepFun X (iidCoefficientMeasure ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun i y => y • v i) (by intros; fun_prop)
  have hm (i : ℕ) : Measurable (X i) := (measurable_pi_apply _).smul_const _
  change charFun ((iidCoefficientMeasure ν).map (fun w => ∑ i ∈ S, X i w)) t = _
  rw [(hi.restrict S).charFun_map_fun_finset_sum_eq_prod (fun i _ => (hm i).aemeasurable),
    Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  have he : (iidCoefficientMeasure ν).map (X i) = ν.map (fun y : ℝ => y • v i) := by
    have hl : MeasurePreserving (fun w : ℕ → ℝ => w i) (iidCoefficientMeasure ν) ν :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
    conv_rhs => rw [← hl.map_eq,Measure.map_map (by fun_prop) hl.measurable]
    rfl
  rw [he,char_linear]

theorem char_map_limit {V : (ℕ → ℝ) → E} (hm : Measurable V)
    {v : ℕ → E} (ha : ∀ᵐ w ∂gaussianCoefficientMeasure, HasSum (fun i => w i • v i) (V w))
    (t : E) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, charFun (gaussianReal 0 1) ⟪v i,t⟫) atTop
      (𝓝 (charFun (gaussianCoefficientMeasure.map V) t)) := by
  simp_rw [← char_vectorSum]
  rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [charFun_apply,integral_map (vectorSum_meas _ _).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : E => Complex.exp (↑⟪x,t⟫ * Complex.I))
      ((iidCoefficientMeasure (gaussianReal 0 1)).map (vectorSum v _)))]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    have := vectorSum_meas v (Finset.range n)
    fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards with w
    rw [Complex.norm_exp_ofReal_mul_I]
  · filter_upwards [ha] with w hw
    have h : Tendsto (fun n => vectorSum v (Finset.range n) w) atTop (𝓝 (V w)) :=
      hw.tendsto_sum_nat
    exact ((h.inner tendsto_const_nhds).ofReal.mul_const Complex.I).cexp

end KacChapterSeven
