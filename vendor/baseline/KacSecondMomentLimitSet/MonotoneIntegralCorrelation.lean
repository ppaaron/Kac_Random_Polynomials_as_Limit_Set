import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

theorem integrable_of_measurable_unit_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hRange : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f P := by
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hRange x).1]; exact (hRange x).2)

theorem integral_mul_ge_of_comonotone_unit_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfRange : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hgRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hTogether : ∀ x y, 0 ≤ (f x - f y) * (g x - g y)) :
    (∫ x, f x ∂P) * (∫ x, g x ∂P) ≤ ∫ x, f x * g x ∂P := by
  have hFI := integrable_of_measurable_unit_range hf hfRange (P := P)
  have hGI := integrable_of_measurable_unit_range hg hgRange (P := P)
  have hFGI : Integrable (fun x => f x * g x) P := integrable_of_measurable_unit_range (hf.mul hg)
    (fun x => ⟨mul_nonneg (hfRange x).1 (hgRange x).1,
      mul_le_one₀ (hfRange x).2 (hgRange x).1 (hgRange x).2⟩)
  have hFF := hFGI.comp_fst P
  have hGG := hFGI.comp_snd P
  have hFG := hFI.mul_prod hGI
  have hGF := hGI.mul_prod hFI
  have hIdentity : (∫ z : Ω × Ω, (f z.1 - f z.2) * (g z.1 - g z.2) ∂P.prod P) =
      2 * ((∫ x, f x * g x ∂P) - (∫ x, f x ∂P) * (∫ x, g x ∂P)) := by
    calc
      _ = ∫ z : Ω × Ω, (f z.1 * g z.1 + f z.2 * g z.2) -
          (f z.1 * g z.2 + g z.1 * f z.2) ∂P.prod P := integral_congr_ae (ae_of_all _ (fun z => by ring))
      _ = ((∫ z : Ω × Ω, f z.1 * g z.1 ∂P.prod P) + (∫ z : Ω × Ω, f z.2 * g z.2 ∂P.prod P)) -
          ((∫ z : Ω × Ω, f z.1 * g z.2 ∂P.prod P) + (∫ z : Ω × Ω, g z.1 * f z.2 ∂P.prod P)) := by
        have hSub := integral_sub (hFF.add hGG) (hFG.add hGF)
        have hSum₀ := integral_add hFF hGG
        have hSum₁ := integral_add hFG hGF
        simp only [Pi.add_apply] at hSub hSum₀ hSum₁
        rw [hSum₀, hSum₁] at hSub
        exact hSub
      _ = _ := by
        have hFst := integral_fun_fst (μ := P) (ν := P) (fun x => f x * g x)
        have hSnd := integral_fun_snd (μ := P) (ν := P) (fun x => f x * g x)
        rw [hFst, hSnd, integral_prod_mul, integral_prod_mul]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        ring
  have hNonneg : (0 : ℝ) ≤ ∫ z : Ω × Ω, (f z.1 - f z.2) * (g z.1 - g z.2) ∂P.prod P :=
    integral_nonneg (fun z : Ω × Ω => hTogether z.1 z.2)
  rw [hIdentity] at hNonneg
  linarith only [hNonneg]

theorem monotone_integral_mul_ge {P : Measure ℝ} [IsProbabilityMeasure P]
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfRange : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hgRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfMono : Monotone f) (hgMono : Monotone g) :
    (∫ x, f x ∂P) * (∫ x, g x ∂P) ≤ ∫ x, f x * g x ∂P := by
  apply integral_mul_ge_of_comonotone_unit_range f g hf hg hfRange hgRange
  intro x y
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfMono h)) (sub_nonpos.mpr (hgMono h))
  · exact mul_nonneg (sub_nonneg.mpr (hfMono h)) (sub_nonneg.mpr (hgMono h))

end KacSecondMomentLimitSet
