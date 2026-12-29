import KacLimitSet2611.NormalizedConvolutionLaw
import KacLimitSet2611.SmoothCDFCutoff

/-! A quantitative smooth-test comparison for normalized independent
sums with matching first and second moments. -/
open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem abs_integral_normalizedConvolution_gap
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm₁ : Integrable (fun x : ℝ => x) μ) (hn₁ : Integrable (fun x : ℝ => x) ν)
    (hm₂ : Integrable (fun x : ℝ => x^2) μ) (hn₂ : Integrable (fun x : ℝ => x^2) ν)
    (hm₃ : Integrable (fun x : ℝ => |x|^3) μ) (hn₃ : Integrable (fun x : ℝ => |x|^3) ν)
    (h₁ : (∫ x : ℝ,x ∂μ)=(∫ x : ℝ,x ∂ν)) (h₂ : (∫ x : ℝ,x^2 ∂μ)=(∫ x : ℝ,x^2 ∂ν))
    {f : ℝ → ℝ} (hf : ∀ k : ℕ, ContDiff ℝ k f)
    {B M : ℝ} (hB : ∀ x, |f x|≤B) (hM : ∀ x, |iteratedDeriv 3 f x|≤M)
    {n : ℕ} (hn : 0 < n) :
    |(∫ x,f x ∂normalizedConvolutionLaw μ n)-(∫ x,f x ∂normalizedConvolutionLaw ν n)|≤
      (M/6)*((∫ x : ℝ,|x|^3 ∂μ)+(∫ x : ℝ,|x|^3 ∂ν))/Real.sqrt (n:ℝ) := by
  let s := Real.sqrt (n:ℝ)
  let t := s⁻¹
  let f₀ (x : ℝ) := f (t*x+0)
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have ht : 0 < t := inv_pos.mpr hs
  have hf₀ : ContDiff ℝ 3 f₀ := (hf 3).comp (by fun_prop)
  have hM₀ (x : ℝ) : |iteratedDeriv 3 f₀ x|≤t^3*M := by
    unfold f₀
    rw [iteratedDeriv_comp_affine_of_smooth hf,abs_mul,abs_pow,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have hB₀ (x : ℝ) : |f₀ x|≤B := hB _
  have hG (z : ℝ) : |(∫ x,f₀ (z+x) ∂μ)-(∫ x,f₀ (z+x) ∂ν)|≤
      (t^3*M/6)*((∫ x : ℝ,|x|^3 ∂μ)+(∫ x : ℝ,|x|^3 ∂ν)) := by
    have hfx : Measurable (fun x : ℝ => f₀ (z+x)) := hf₀.continuous.measurable.comp (by fun_prop)
    exact abs_integral_difference_le_of_two_moments μ ν hf₀ hM₀ z
      (integrable_bounded_real hfx (fun _ => hB₀ _))
      (integrable_bounded_real hfx (fun _ => hB₀ _)) hm₁ hn₁ hm₂ hn₂ hm₃ hn₃ h₁ h₂
  have hC := abs_integral_convolutionPower_gap μ ν hf₀.continuous.measurable hB₀ hG n 0
  simp only [zero_add] at hC
  have he (ρ : Measure ℝ) : (∫ x,f x ∂normalizedConvolutionLaw ρ n)=
      ∫ x,f₀ x ∂realConvolutionPower ρ n := by
    unfold normalizedConvolutionLaw
    have hm : Measurable (fun x : ℝ => x/Real.sqrt (n:ℝ)) := measurable_id.div_const _
    rw [integral_map hm.aemeasurable (hf 0).continuous.measurable.aestronglyMeasurable]
    congr 1
    funext x
    change f (x/s)=f (s⁻¹*x+0)
    congr 1
    ring
  rw [he,he]
  refine hC.trans_eq ?_
  have hsq : s^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : (n:ℝ)*t^3=1/s := by
    unfold t
    rw [←hsq]
    field_simp [hs.ne']
  calc
    _ = ((n:ℝ)*t^3)*(M/6)*((∫ x : ℝ,|x|^3 ∂μ)+(∫ x : ℝ,|x|^3 ∂ν)) := by ring
    _ = _ := by rw [hp]; ring

end KacLimitSet2611

