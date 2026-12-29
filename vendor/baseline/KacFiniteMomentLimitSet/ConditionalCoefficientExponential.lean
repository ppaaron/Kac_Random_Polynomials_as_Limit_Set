import KacFiniteMomentLimitSet.StandardizedTruncation
import KacFiniteMomentLimitSet.BoundedLocalMGF

set_option autoImplicit false

/-! Local exponential bounds for the two marginal coefficient sequences.
These control incomplete blocks without using a deterministic d*B bound. -/

open MeasureTheory ProbabilityTheory

namespace KacFiniteMomentLimitSet

theorem conditional_centered_mean_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B : ℝ}
    (hp : 1 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) :
    (∫ x : ℝ, x - truncationMean ν B ∂smallCoefficientLaw ν B) = 0 := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  have hId := conditional_id_integrable hp hM hMass
  calc
    _ = (∫ x : ℝ, x ∂smallCoefficientLaw ν B) - ∫ _ : ℝ, truncationMean ν B ∂smallCoefficientLaw ν B :=
      integral_sub hId (integrable_const _)
    _ = 0 := by rw [integral_const]; simp [truncationMean]

theorem conditional_centered_local_mgf
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B t : ℝ}
    (hB : 0 < B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hVar : truncationVariance ν B ≤ 2)
    (ht : |t| ≤ 1 / (2 * B)) :
    Integrable (fun x : ℝ => Real.exp (t * (x - truncationMean ν B))) (smallCoefficientLaw ν B) ∧
      mgf (fun x : ℝ => x - truncationMean ν B) (smallCoefficientLaw ν B) t ≤
        Real.exp ((2 * Real.exp 1) * t ^ 2) := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  have hLid : MemLp (fun x : ℝ => x) 2 (smallCoefficientLaw ν B) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (conditional_square_integrable hp hM hMass)
  have hL : MemLp (fun x : ℝ => x - truncationMean ν B) 2 (smallCoefficientLaw ν B) :=
    hLid.sub (memLp_const _)
  have hMean := conditional_centered_mean_zero (by linarith : 1 ≤ p) hM hMass
  have hBound : ∀ᵐ x ∂smallCoefficientLaw ν B, |x - truncationMean ν B| ≤ 2 * B := by
    have hμ := truncationMean_abs_le_cutoff (by linarith : 1 ≤ p) hM hMass
    filter_upwards [smallCoefficientLaw_ae_bounded ν B] with x hx
    linarith only [abs_sub x (truncationMean ν B), hx, hμ]
  have hScale : |t| * (2 * B) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp ht
  have h := bounded_centered_local_mgf (measurable_id.sub_const _) hL hBound hMean hVar hScale
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1
  ring

theorem scaled_standardGaussian_local_mgf {σ t : ℝ} (hσ : σ ^ 2 ≤ 2) :
    Integrable (fun x : ℝ => Real.exp (t * (σ * x))) (gaussianReal 0 1) ∧
      mgf (fun x : ℝ => σ * x) (gaussianReal 0 1) t ≤ Real.exp ((2 * Real.exp 1) * t ^ 2) := by
  have hEq (x : ℝ) : t * (σ * x) = (t * σ) * x := by ring
  have hInt := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * σ)
  refine ⟨by simpa only [hEq] using hInt, ?_⟩
  change (∫ x : ℝ, Real.exp (t * (σ * x)) ∂gaussianReal 0 1) ≤ _
  simp_rw [hEq]
  change mgf id (gaussianReal 0 1) (t * σ) ≤ _
  rw [mgf_id_gaussianReal]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hσ (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)) (sq_nonneg t)
  norm_num
  nlinarith only [h₁, h₂, sq_nonneg t]

end KacFiniteMomentLimitSet
