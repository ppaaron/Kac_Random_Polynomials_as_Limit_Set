import KacChapterSeven.OutwardIntegrals
import KacChapterSeven.Symmetrization

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem outward_positive_le (k : ℕ) :
    ENNReal.ofReal (scale k)⁻¹ • positivePart (scale k) ≤ rawOutward := by
  refine le_trans ?_ (Measure.le_sum outwardLayer k)
  unfold outwardLayer
  rw [smul_add]
  exact Measure.le_add_left le_rfl

theorem raw_infinite_square : ¬ Integrable (fun x : ℝ => x^2) rawOutward := by
  intro h
  obtain ⟨k,hk⟩ := (scale_tendsto.eventually
    (eventually_gt_atTop (6 * ∫ x : ℝ, x^2 ∂rawOutward))).exists
  have ha : 0 < scale k := zero_lt_one.trans_le (scale_one_le k)
  have hle := integral_mono_measure (outward_positive_le k)
    (ae_of_all _ (fun x => sq_nonneg x)) h
  rw [integral_smul_measure, positivePart_square, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, inv_mul_le_iff₀ ha] at hle
  nlinarith [exp_ge_quadratic ha.le]

theorem raw_mass_pos : 0 < rawOutward univ := by
  by_contra! h
  have he := Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp h)
  exact raw_infinite_square (by rw [he]; simp)

theorem raw_ac : rawOutward ≪ volume := by
  have hl (k : ℕ) : outwardLayer k ≪ volume := by
    have h₁ : symmetricPart (scale k) ≪ volume :=
      Measure.absolutelyContinuous_of_le ((symPart_le _).trans Measure.restrict_le_self)
    have h₂ : positivePart (scale k) ≪ volume :=
      Measure.absolutelyContinuous_restrict.smul_left _
    exact (h₁.add_left h₂).smul_left _
  intro s hs
  rw [rawOutward, Measure.sum_apply_of_countable]
  simp [fun k => hl k hs]

theorem outwardY_probability : IsProbabilityMeasure outwardY := by
  letI := raw_finite
  constructor
  rw [outwardY, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel raw_mass_pos.ne' (measure_ne_top _ _)]

theorem outwardY_first : Integrable (fun x : ℝ => x) outwardY :=
  raw_first.smul_measure (ENNReal.inv_ne_top.mpr raw_mass_pos.ne')

theorem outwardY_infinite : ¬ Integrable (fun x : ℝ => x^2) outwardY := by
  letI := raw_finite
  intro h
  exact raw_infinite_square ((integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr (measure_ne_top rawOutward univ))
    (ENNReal.inv_ne_top.mpr raw_mass_pos.ne')).mp h)

/-- The exact first law is a centred, absolutely continuous probability
measure with a finite first absolute moment and infinite second moment. -/
theorem outward_heavy : HeavyLaw outwardLaw := by
  letI := outwardY_probability
  let m := ∫ y : ℝ, y ∂outwardY
  have hm : Measurable (fun x : ℝ => x-m) := by fun_prop
  have hc : Integrable (fun x : ℝ => x-m) outwardY :=
    outwardY_first.sub (integrable_const _)
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_, ?_, ?_⟩
  · have h : outwardY ≪ volume := raw_ac.smul_left _
    have h' := h.map hm
    rw [(measurePreserving_sub_right volume m).map_eq] at h'
    exact h'
  · exact (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr hc
  · rw [outwardLaw, integral_map hm.aemeasurable (by fun_prop),
      integral_sub outwardY_first (integrable_const _)]
    simp [m]
  · intro h
    apply infinite_square_translate outwardY_infinite (-m)
    simpa only [Function.comp_def, sub_eq_add_neg] using h.comp_measurable hm

end KacChapterSeven
