import KacLimitSet2611.GaussianGridScalarKernel
import KacLimitSet2611.GaussianSignGrid
import KacLimitSet2611.WienerHopfDensityLipschitz

/-! Uniform entry bounds for the normalized scalar grid matrix. -/

open MeasureTheory Set Matrix

namespace KacLimitSet2611

noncomputable def gaussianUniformNodes (L : ℝ) (m : ℕ) (j : Fin (m+2)) : ℝ :=
  gaussianGridPoint 0 L m j.val

noncomputable def gaussianNormalizedGridWienerHopfMatrix (L : ℝ) (m : ℕ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  (gaussianGridStep 0 L m)⁻¹ • gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)

theorem gaussianUniformNodes_succ_sub (L : ℝ) (m : ℕ) (i : Fin (m+1)) :
    gaussianUniformNodes L m i.succ-gaussianUniformNodes L m i.castSucc =
      gaussianGridStep 0 L m := by
  exact gaussianGridPoint_succ_sub 0 L m i.val

theorem gaussianGridStep_pos {L : ℝ} (hL : 0 < L) (m : ℕ) :
    0 < gaussianGridStep 0 L m := by
  simp only [gaussianGridStep, sub_zero]
  exact div_pos hL (by positivity)

theorem gaussianGridStep_mul_cells (L : ℝ) (m : ℕ) :
    gaussianGridStep 0 L m*((m:ℝ)+1) = L := by
  rw [gaussianGridStep, sub_zero, div_mul_cancel₀ _ (by positivity)]

private theorem abs_integral_whDensity_sub_const_le {a b : ℝ} (hab : a ≤ b)
    (y c δ : ℝ) (hδ : ∀ t ∈ Icc a b, |(t-y)-c| ≤ δ) :
    |(∫ t in a..b, whDensity (t-y))-(b-a)*whDensity c| ≤ ((1/Real.pi)*δ)*(b-a) := by
  have hc : Continuous (fun t : ℝ => whDensity (t-y)) :=
    continuous_whDensity.comp (continuous_id.sub continuous_const)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun t => whDensity (t-y)-whDensity c) (C := (1/Real.pi)*δ)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      apply (abs_whDensity_sub_le _ _).trans
      exact mul_le_mul_of_nonneg_left
        (hδ t (by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc ht)) (by positivity))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

theorem gaussianNormalizedGridWienerHopfMatrix_abs_le {L : ℝ} (hL : 0 < L)
    (m : ℕ) (i j : Fin (m+1)) :
    |gaussianNormalizedGridWienerHopfMatrix L m i j| ≤ 1/Real.pi := by
  let x := gaussianUniformNodes L m
  let δ := gaussianGridStep 0 L m
  have hp : 0 < δ := gaussianGridStep_pos hL m
  have hxm : Monotone x := fun i j hij => gaussianGridPoint_mono hL.le m (Fin.le_def.mp hij)
  have hinc (y : ℝ) := gaussianGridEndpointIncrement_bounds x hxm y i
  have hd : x i.succ-x i.castSucc = δ := gaussianUniformNodes_succ_sub L m i
  simp only [gaussianGridEndpointIncrement, hd] at hinc
  change |δ⁻¹ * gaussianDiscreteWienerHopfMatrix x i j| ≤ _
  rw [gaussianDiscreteWienerHopfMatrix_apply]
  have h₁ := hinc (x j.castSucc)
  have h₂ := hinc (x j.succ)
  have hn : 0 ≤ 1/2*((∫ t in x i.castSucc..x i.succ, whDensity (t-x j.castSucc)) +
      ∫ t in x i.castSucc..x i.succ, whDensity (t-x j.succ)) := by linarith [h₁.1,h₂.1]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) hn)]
  calc
    _ ≤ δ⁻¹*(δ*(1/Real.pi)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      have he : (2/Real.pi)*δ = 2*(δ*(1/Real.pi)) := by ring
      linarith only [h₁.2,h₂.2,he]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

theorem gaussianNormalizedGridWienerHopfMatrix_approx {L : ℝ} (hL : 0 < L)
    (m : ℕ) (i j : Fin (m+1)) :
    |gaussianNormalizedGridWienerHopfMatrix L m i j -
        whDensity (gaussianGridPoint 0 L m i.val-gaussianGridPoint 0 L m j.val)| ≤
      (1/Real.pi)*gaussianGridStep 0 L m := by
  let x := gaussianUniformNodes L m
  let δ := gaussianGridStep 0 L m
  let a := x i.castSucc
  let b := x i.succ
  let l := x j.castSucc
  let r := x j.succ
  let c := a-l
  have hp : 0 < δ := gaussianGridStep_pos hL m
  have hab : b-a = δ := gaussianUniformNodes_succ_sub L m i
  have hlr : r-l = δ := gaussianUniformNodes_succ_sub L m j
  have hle : a ≤ b := sub_nonneg.mp (hab ▸ hp.le)
  have h₁ := abs_integral_whDensity_sub_const_le hle l c δ (fun t ht => by
    rw [show t-l-c=t-a by dsimp only [c]; ring]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2])
  have h₂ := abs_integral_whDensity_sub_const_le hle r c δ (fun t ht => by
    apply abs_le.mpr
    dsimp only [c]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  rw [hab] at h₁ h₂
  let I₁ := ∫ t in a..b, whDensity (t-l)
  let I₂ := ∫ t in a..b, whDensity (t-r)
  change |δ⁻¹ * gaussianDiscreteWienerHopfMatrix x i j-whDensity c| ≤ _
  rw [gaussianDiscreteWienerHopfMatrix_apply]
  change |δ⁻¹*(1/2*(I₁+I₂))-whDensity c| ≤ (1/Real.pi)*δ
  have he : δ⁻¹*(1/2*(I₁+I₂))-whDensity c =
      ((2*δ)⁻¹)*((I₁-δ*whDensity c)+(I₂-δ*whDensity c)) := by
    field_simp [hp.ne']
    ring
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2*δ))]
  calc
    _ ≤ (2*δ)⁻¹*(((1/Real.pi)*δ)*δ+((1/Real.pi)*δ)*δ) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity)
    _ = _ := by
      field_simp [hp.ne']
      norm_num

end KacLimitSet2611
