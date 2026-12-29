import KacLimitSet2611.TaylorMomentReplacement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Convolution

/-! A uniform one-coordinate test-function estimate telescopes along
independent finite sums. -/
open MeasureTheory Set Finset

namespace KacLimitSet2611

theorem integrable_bounded_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f)
    {B : ℝ} (hb : ∀ x,|f x|≤B) : Integrable f μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))

theorem integral_addConvolution_of_bounded
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x,|f x|≤B) (z : ℝ) :
    (∫ t,f (z+t) ∂(μ ∗ ν)) = ∫ x,∫ y,f ((z+x)+y) ∂ν ∂μ := by
  have hP : Integrable (fun p : ℝ×ℝ => f (z+(p.1+p.2))) (μ.prod ν) :=
    integrable_bounded_real (hf.comp (by fun_prop)) (fun _ => hB _)
  unfold Measure.conv
  have hp : Measurable (fun p : ℝ×ℝ => p.1+p.2) := measurable_fst.add measurable_snd
  have hz : Measurable (fun t : ℝ => f (z+t)) := hf.comp (by fun_prop)
  rw [integral_map hp.aemeasurable hz.aestronglyMeasurable]
  rw [integral_prod _ hP]
  simp only [add_assoc]

theorem abs_integral_convolution_right_gap
    (ρ μ ν : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) {B D : ℝ} (hB : ∀ x,|f x|≤B)
    (hD : ∀ z, |(∫ x,f (z+x) ∂μ)-(∫ x,f (z+x) ∂ν)|≤D) (z : ℝ) :
    |(∫ x,f (z+x) ∂(ρ ∗ μ))-(∫ x,f (z+x) ∂(ρ ∗ ν))|≤D := by
  rw [integral_addConvolution_of_bounded ρ μ hf hB,integral_addConvolution_of_bounded ρ ν hf hB]
  have hInt (σ : Measure ℝ) [IsProbabilityMeasure σ] :
      Integrable (fun x => ∫ y,f ((z+x)+y) ∂σ) ρ := by
    have hI : Integrable (fun p : ℝ×ℝ => f ((z+p.1)+p.2)) (ρ.prod σ) :=
      integrable_bounded_real (hf.comp (by fun_prop)) (fun _ => hB _)
    exact hI.integral_prod_left
  rw [←integral_sub (hInt μ) (hInt ν)]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono ((hInt μ).sub (hInt ν)).abs (integrable_const D) (fun x => hD (z+x))
  simpa only [integral_const,probReal_univ,one_smul] using h

noncomputable def realConvolutionPower (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => realConvolutionPower μ n ∗ μ

instance realConvolutionPower_isProbabilityMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (realConvolutionPower μ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    change IsProbabilityMeasure (realConvolutionPower μ n ∗ μ)
    letI := ih
    infer_instance

theorem abs_integral_convolutionPower_gap
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) {B D : ℝ} (hB : ∀ x,|f x|≤B)
    (hD : ∀ z, |(∫ x,f (z+x) ∂μ)-(∫ x,f (z+x) ∂ν)|≤D) (n : ℕ) (z : ℝ) :
    |(∫ x,f (z+x) ∂realConvolutionPower μ n)-
      (∫ x,f (z+x) ∂realConvolutionPower ν n)|≤(n:ℝ)*D := by
  induction n generalizing z with
  | zero => simp only [realConvolutionPower,sub_self,abs_zero,Nat.cast_zero,zero_mul,le_rfl]
  | succ n ih =>
    let A := ∫ x,f (z+x) ∂(realConvolutionPower μ n ∗ μ)
    let B' := ∫ x,f (z+x) ∂(realConvolutionPower μ n ∗ ν)
    let C := ∫ x,f (z+x) ∂(realConvolutionPower ν n ∗ ν)
    have h₁ : |A-B'|≤D := abs_integral_convolution_right_gap (realConvolutionPower μ n) μ ν hf hB hD z
    have h₂ : |B'-C|≤(n:ℝ)*D := by
      unfold B' C
      rw [Measure.conv_comm _ ν,Measure.conv_comm _ ν]
      exact abs_integral_convolution_right_gap ν (realConvolutionPower μ n) (realConvolutionPower ν n)
        hf hB ih z
    change |A-C|≤((n+1:ℕ):ℝ)*D
    calc
      _ = |(A-B')+(B'-C)| := by congr 1; ring
      _ ≤ |A-B'|+|B'-C| := abs_add_le _ _
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by push_cast; ring)

end KacLimitSet2611

