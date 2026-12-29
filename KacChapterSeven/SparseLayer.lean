import KacChapterSeven.Laws

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem layer_mass_bounds {h L : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) :
    0 ≤ h / (2 * L^2) ∧ 0 ≤ 1 - h / L^2 := by
  have h0 := hh.1
  have h1 := hh.2
  constructor
  · positivity
  · rw [sub_nonneg, div_le_iff₀ (by nlinarith : 0 < L^2)]
    nlinarith

theorem layer_probability {h L : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) :
    IsProbabilityMeasure (layerLaw h L) := by
  obtain ⟨ha,hb⟩ := layer_mass_bounds hh hl
  have hL : 0 < L := by linarith
  constructor
  simp only [layerLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add ha ha, ← ENNReal.ofReal_add (add_nonneg ha ha) hb]
  rw [show h / (2*L^2) + h / (2*L^2) + (1-h/L^2) = 1 by field_simp; ring, ENNReal.ofReal_one]

theorem layer_integrable (h L : ℝ) (f : ℝ → ℝ) : Integrable f (layerLaw h L) := by
  unfold layerLaw
  have hi (x c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  exact ((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)

theorem layer_integral {h L : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) (f : ℝ → ℝ) :
    (∫ x, f x ∂layerLaw h L) =
      h / (2*L^2) * f L + h / (2*L^2) * f (-L) + (1-h/L^2) * f 0 := by
  obtain ⟨ha,hb⟩ := layer_mass_bounds hh hl
  have hi (x c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [layerLaw, integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

theorem layer_nonzero {h L : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) :
    (layerLaw h L).real {x | x ≠ 0} = h / L^2 := by
  have hL : L ≠ 0 := by linarith
  have hm : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0:ℝ)).compl
  have hv := layer_integral hh hl ({x : ℝ | x ≠ 0}.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one] at hv
  rw [hv]
  simp [hL]
  ring

theorem layer_mean {h L : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) :
    (∫ x : ℝ, x ∂layerLaw h L) = 0 := by
  rw [layer_integral hh hl]
  ring

theorem layer_square {h L : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) :
    (∫ x : ℝ, x^2 ∂layerLaw h L) = h := by
  have hL : 0 < L := by linarith
  rw [layer_integral hh hl]
  simp
  field_simp
  ring

theorem layer_rpow {h L p : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) (hp : 0 < p) :
    (∫ x : ℝ, ‖x‖^p ∂layerLaw h L) = h * L^(p-2) := by
  have hL : 0 < L := by linarith
  rw [layer_integral hh hl, Real.rpow_sub hL, Real.rpow_two]
  simp only [norm_neg, Real.norm_eq_abs, abs_of_pos hL, abs_zero, Real.zero_rpow hp.ne']
  ring

theorem layer_symm (h L : ℝ) :
    (layerLaw h L).map (fun x => -x) = layerLaw h L := by
  simp only [layerLaw, Measure.map_add _ _ (measurable_neg), Measure.map_smul,
    Measure.map_dirac, neg_neg, neg_zero]
  rw [add_comm (_ • Measure.dirac (-L)) (_ • Measure.dirac L)]

end KacChapterSeven
