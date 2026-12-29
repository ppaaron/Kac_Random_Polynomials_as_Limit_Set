import KacSecondMomentLimitSet.MonotoneIntegralCorrelation

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

def UnitAssociated {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ f g : Ω → ℝ, Measurable f → Measurable g →
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
    Monotone f → Monotone g →
      (∫ x, f x ∂P) * (∫ x, g x ∂P) ≤ ∫ x, f x * g x ∂P

theorem real_unit_associated (P : Measure ℝ) [IsProbabilityMeasure P] : UnitAssociated P :=
  fun f g hf hg hfRange hgRange hfMono hgMono => monotone_integral_mul_ge f g hf hg hfRange hgRange hfMono hgMono

set_option maxHeartbeats 4000000 in
theorem unit_associated_prod {Ω₁ Ω₂ : Type*} [Preorder Ω₁] [Preorder Ω₂]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P : Measure Ω₁) (Q : Measure Ω₂) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : UnitAssociated P) (hQ : UnitAssociated Q) : UnitAssociated (P.prod Q) := by
  intro f g hf hg hfRange hgRange hfMono hgMono
  let F (x : Ω₁) := ∫ y, f (x, y) ∂Q
  let G (x : Ω₁) := ∫ y, g (x, y) ∂Q
  let H (x : Ω₁) := ∫ y, f (x, y) * g (x, y) ∂Q
  have hfPart (x : Ω₁) : Measurable (fun y => f (x, y)) := hf.comp measurable_prodMk_left
  have hgPart (x : Ω₁) : Measurable (fun y => g (x, y)) := hg.comp measurable_prodMk_left
  have hfPartI (x : Ω₁) : Integrable (fun y => f (x, y)) Q :=
    integrable_of_measurable_unit_range (hfPart x) (fun y => hfRange (x, y))
  have hgPartI (x : Ω₁) : Integrable (fun y => g (x, y)) Q :=
    integrable_of_measurable_unit_range (hgPart x) (fun y => hgRange (x, y))
  have hfgRange (z : Ω₁ × Ω₂) : 0 ≤ f z * g z ∧ f z * g z ≤ 1 :=
    ⟨mul_nonneg (hfRange z).1 (hgRange z).1, mul_le_one₀ (hfRange z).2 (hgRange z).1 (hgRange z).2⟩
  have hfgPartI (x : Ω₁) : Integrable (fun y => f (x, y) * g (x, y)) Q :=
    integrable_of_measurable_unit_range ((hfPart x).mul (hgPart x)) (fun y => hfgRange (x, y))
  have hF : Measurable F := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hH : Measurable H := (hf.mul hg).stronglyMeasurable.integral_prod_right'.measurable
  have hFRange (x : Ω₁) : 0 ≤ F x ∧ F x ≤ 1 := by
    refine ⟨integral_nonneg (fun y => (hfRange (x, y)).1), ?_⟩
    have hh := integral_mono (hfPartI x) (integrable_const (1 : ℝ)) (fun y => (hfRange (x, y)).2)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hGRange (x : Ω₁) : 0 ≤ G x ∧ G x ≤ 1 := by
    refine ⟨integral_nonneg (fun y => (hgRange (x, y)).1), ?_⟩
    have hh := integral_mono (hgPartI x) (integrable_const (1 : ℝ)) (fun y => (hgRange (x, y)).2)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hHRange (x : Ω₁) : 0 ≤ H x ∧ H x ≤ 1 := by
    refine ⟨integral_nonneg (fun y => (hfgRange (x, y)).1), ?_⟩
    have hh := integral_mono (hfgPartI x) (integrable_const (1 : ℝ)) (fun y => (hfgRange (x, y)).2)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hFMono : Monotone F := by
    intro x x' hxx
    exact integral_mono (hfPartI x) (hfPartI x') (fun y => hfMono ⟨hxx, le_rfl⟩)
  have hGMono : Monotone G := by
    intro x x' hxx
    exact integral_mono (hgPartI x) (hgPartI x') (fun y => hgMono ⟨hxx, le_rfl⟩)
  have hFGI : Integrable (fun x => F x * G x) P := integrable_of_measurable_unit_range (hF.mul hG)
    (fun x => ⟨mul_nonneg (hFRange x).1 (hGRange x).1, mul_le_one₀ (hFRange x).2 (hGRange x).1 (hGRange x).2⟩)
  have hHI : Integrable H P := integrable_of_measurable_unit_range hH hHRange
  have hTogether (x : Ω₁) : F x * G x ≤ H x :=
    hQ (fun y => f (x, y)) (fun y => g (x, y)) (hfPart x) (hgPart x)
      (fun y => hfRange (x, y)) (fun y => hgRange (x, y))
      (fun y y' hyy => hfMono ⟨le_rfl, hyy⟩) (fun y y' hyy => hgMono ⟨le_rfl, hyy⟩)
  have hfI : Integrable f (P.prod Q) := integrable_of_measurable_unit_range hf hfRange
  have hgI : Integrable g (P.prod Q) := integrable_of_measurable_unit_range hg hgRange
  have hfgI : Integrable (fun z => f z * g z) (P.prod Q) := integrable_of_measurable_unit_range (hf.mul hg) hfgRange
  calc
    _ = (∫ x, F x ∂P) * (∫ x, G x ∂P) := by rw [integral_prod f hfI, integral_prod g hgI]
    _ ≤ ∫ x, F x * G x ∂P := hP F G hF hG hFRange hGRange hFMono hGMono
    _ ≤ ∫ x, H x ∂P := integral_mono hFGI hHI hTogether
    _ = _ := (integral_prod (fun z => f z * g z) hfgI).symm

end KacSecondMomentLimitSet
