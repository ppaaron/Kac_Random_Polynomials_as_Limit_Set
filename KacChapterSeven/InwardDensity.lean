import KacChapterSeven.InwardLaw
import KacChapterSeven.IntervalBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

/-- Every interval has mass bounded by its length. -/
def IntervalDensity (ν : Measure ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → ν (Icc a b) ≤ ENNReal.ofReal (b-a)

theorem interval_density_convolution {ν : Measure ℝ} (hv : IntervalDensity ν)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IntervalDensity (Measure.conv ν μ) := by
  intro a b hab
  have hm : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := by fun_prop
  rw [Measure.conv,Measure.map_apply hm measurableSet_Icc,
      Measure.prod_apply_symm (measurableSet_Icc.preimage hm)]
  refine le_trans (b := ∫⁻ _ : ℝ, ENNReal.ofReal (b-a) ∂μ) (lintegral_mono ?_) (by simp)
  intro y
  have h := hv (a-y) (b-y) (by linarith)
  rw [show b-y-(a-y) = b-a by ring] at h
  apply le_trans _ h
  apply measure_mono
  intro x hx
  change a ≤ x+y ∧ x+y ≤ b at hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem inward_interval_density {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) : IntervalDensity (inwardLaw m b) := by
  letI := marks_prob (all_scales hp (by linarith))
  letI := Measure.isProbabilityMeasure_map (mark_sum_integrable hp hL).aemeasurable
  rw [inward_convolution hp hL]
  apply interval_density_convolution
  intro a b hab
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc a b)) := integrable_const _
  refine (integral_mono (integrable_gaussianPDFReal 0 1).integrableOn hi normal_pdf_bound).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)]

theorem evaluation_interval_density {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : IntervalDensity ν) (n : ℕ) (x : ℝ) :
    IntervalDensity ((iidCoefficientMeasure ν).map (fun ξ => kacEval ξ n x)) := by
  let F (i : ℕ) (ξ : Path) := ξ i * x ^ i
  have hf (i : ℕ) : Measurable (F i) := (measurable_pi_apply i).mul_const _
  have hi : iIndepFun F (iidCoefficientMeasure ν) :=
    (iidCoefficient_independent ν).comp (fun i z => z * x ^ i)
      (fun _ => measurable_id.mul_const _)
  let S := (Finset.range (n+1)).erase 0
  let G := ∑ i ∈ S, F i
  have hg : Measurable G := by
    have h := Finset.measurable_sum S (fun i _ => hf i)
    simpa only [G, ← Finset.sum_apply] using h
  have h0 : (iidCoefficientMeasure ν).map (F 0) = ν := by
    rw [show F 0 = Function.eval (β := fun _ : ℕ => ℝ) 0 by ext ξ; simp [F]]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).map_eq
  have hd : IndepFun (F 0) G (iidCoefficientMeasure ν) :=
    (hi.indepFun_finset_sum_of_notMem hf (s := S) (by simp [S] : (0:ℕ) ∉ S)).symm
  have he : (fun ξ => kacEval ξ n x) = F 0 + G := by
    ext ξ
    rw [Pi.add_apply, show G ξ = ∑ i ∈ S, F i ξ by exact Finset.sum_apply ξ S F]
    exact (Finset.add_sum_erase (Finset.range (n+1)) (fun i => F i ξ) (by simp : 0 ∈ Finset.range (n+1))).symm
  letI := Measure.isProbabilityMeasure_map hg.aemeasurable (μ := iidCoefficientMeasure ν)
  rw [he,hd.map_add_eq_map_conv_map (hf 0) hg,h0]
  exact interval_density_convolution hv _

theorem evaluation_small {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : IntervalDensity ν) (n : ℕ) (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (iidCoefficientMeasure ν).real {ξ | |kacEval ξ n x| ≤ δ} ≤ 2*δ := by
  have hm : Measurable (fun ξ => kacEval ξ n x) := by unfold kacEval; fun_prop
  have h := evaluation_interval_density hv n x (-δ) δ (by linarith)
  rw [Measure.map_apply hm measurableSet_Icc,show δ - -δ = 2*δ by ring] at h
  rw [show {ξ | |kacEval ξ n x| ≤ δ} = (fun ξ => kacEval ξ n x) ⁻¹' Icc (-δ) δ by
    ext ξ; simp only [mem_setOf_eq,mem_preimage,mem_Icc,abs_le]]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

end KacChapterSeven
