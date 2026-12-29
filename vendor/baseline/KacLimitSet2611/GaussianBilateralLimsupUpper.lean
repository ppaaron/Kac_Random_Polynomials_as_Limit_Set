import KacLimitSet2611.GaussianGridDeterminantReduction
import KacLimitSet2611.GaussianGridFredholmLimit
import KacLimitSet2611.GaussianGridScalarCoercivity
import KacLimitSet2611.EndpointCorrectionBound
import KacLimitSet2611.GaussianDegreePressureEnvelope

/-! The upper inequality of the Gaussian degree-family limsup theorem. The
actual count inherits a polynomial upper envelope from the grid determinant
factorization and the scalar Fredholm limit. -/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology Matrix

namespace KacLimitSet2611

theorem gaussianZeroCount_mgf_sq_le_Fredholm_polynomial {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 ≤ θ) :
    (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)^2 ≤
      whFredholmKernelSeries L (Real.exp (2*θ)-1) *
        (endpointDeterminantConstant ((1-Real.exp θ)/2)*(1+L)^4) := by
  let q := Real.exp (2*θ)-1
  let p := (1-Real.exp θ)/2
  let M (m : ℕ) := mgf (fun ω => (gaussianGridSignCount 0 L m ω : ℝ)) gaussianCoefficientMeasure θ
  let R (m : ℕ) := gaussianGridScalarMatrix L q m
  let C := endpointDeterminantConstant p*(1+L)^4
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have he : ∀ᶠ m in atTop, (M m)^2 ≤ |(R m).det| * C := by
    filter_upwards [eventually_gaussianGridScalarMatrix_coercive hL hq] with m hm
    let x := gaussianUniformNodes L m
    let g := gaussianGridEndpointIncrement x (x 0)
    let h := gaussianGridEndpointIncrement x (x (Fin.last (m+1)))
    let S := cellSignMatrix (m+1)
    let δ := gaussianGridStep 0 L m
    have hδ := (gaussianGridStep_pos hL m).le
    have hxm : Monotone x := fun i j hij => gaussianGridPoint_mono hL.le m (Fin.le_def.mp hij)
    have hlen : δ*(Fintype.card (Fin (m+1)):ℝ) = L := by
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact gaussianGridStep_mul_cells L m
    have hinc (y : ℝ) (i : Fin (m+1)) :
      |gaussianGridEndpointIncrement x y i| ≤ (2/Real.pi)*δ := by
      have hi := gaussianGridEndpointIncrement_bounds x hxm y i
      have hx : x i.succ-x i.castSucc = δ := gaussianUniformNodes_succ_sub L m i
      rw [abs_of_nonneg hi.1]
      simpa only [hx] using hi.2
    have hS (i j : Fin (m+1)) : |S i j| ≤ 1 := by
      change |cellSignMatrix _ i j| ≤ _
      rw [cellSignMatrix_apply]
      rcases lt_trichotomy i j with hlt | hij | hlt
      · norm_num [hlt, hlt.asymm]
      · subst j
        norm_num
      · norm_num [hlt, hlt.asymm]
    have hu := matrix_isUnit_det_of_coercive (R m) (by norm_num : (1/2:ℝ)>0) hm
    have hv (v : Fin (m+1) → ℝ) :
      euclideanVectorNorm ((R m)⁻¹ *ᵥ v) ≤ 2*euclideanVectorNorm v := by
      have hv' := norm_inv_mulVec_le_of_coercive (R m) hu (by norm_num : (1/2:ℝ)>0) hm v
      have he : euclideanVectorNorm v/(1/2:ℝ) = 2*euclideanVectorNorm v := by ring
      simpa only [he] using hv'
    have hb := abs_endpointCorrection_det_le p L δ hδ hlen (R m) S g h
      (hinc (x 0)) (hinc (x (Fin.last (m+1)))) hS hv
    have hf := gaussianGrid_sign_count_mgf_sq_factor hL m θ hu
    change (M m)^2 = (R m).det *
      (1+endpointUpdateV₁ p g S*(R m)⁻¹*endpointUpdateU₁ p g h+endpointUpdateV₂ g*endpointUpdateU₂ p).det at hf
    calc
      _ ≤ |(M m)^2| := le_abs_self _
      _ ≤ _ := by
        rw [hf, abs_mul]
        exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hM := (tendsto_gaussianGrid_sign_count_mgf hL θ).pow 2
  have hF := ((tendsto_gaussianGrid_scalar_det hL q).abs).mul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C))
  have hh := le_of_tendsto_of_tendsto hM hF he
  have hpos := whFredholmKernelSeries_pos L q hL.le (by linarith : -1 < q)
  simpa only [abs_of_pos hpos, C, p, q] using hh

theorem gaussianDegreeExterior_ae_limsup_le_critical (a b : ℕ → ℝ)
    (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < b n)
    (hb : Tendsto (fun n => b n/Real.log n) atTop (𝓝 (1/2))) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      limsup (fun n : ℕ => (gaussianDegreeExteriorZeroCount n (a n) (b n) ω : ℝ) / Real.log n)
        atTop ≤ kacCriticalLevel := by
  have hlen : Tendsto (fun n => (2*b n)/Real.log n) atTop (𝓝 1) := by
    have h := hb.const_mul 2
    norm_num at h
    simpa only [← mul_div_assoc] using h
  apply gaussianDegreeExterior_ae_limsup_le_critical_of_polynomial_envelope a b hab hlen
  intro θ hθ
  exact ⟨endpointDeterminantConstant ((1-Real.exp θ)/2),
    endpointDeterminantConstant_pos _, 4, (eventually_gt_atTop 0).mono (fun L hL =>
      gaussianZeroCount_mgf_sq_le_Fredholm_polynomial hL hθ.le)⟩

end KacLimitSet2611
