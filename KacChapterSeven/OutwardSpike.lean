import KacChapterSeven.OutwardTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def normalizer : ℝ := ((rawOutward univ)⁻¹).toReal
def shift : ℝ := ∫ y, y ∂outwardY
def height (k : ℕ) := Real.exp (scale k)

theorem height_pos (k : ℕ) : 0 < height k := Real.exp_pos _

theorem height_tendsto : Tendsto height atTop atTop := Real.tendsto_exp_atTop.comp scale_tendsto

theorem normalizer_pos : 0 < normalizer := by
  letI := raw_finite
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr raw_mass_pos.ne')

theorem spike_mass (k : ℕ) :
    normalizer / (2 * scale k * height k) ≤
      outwardY.real (Ioo (height k / 2) (height k)) := by
  letI := outwardY_probability
  let B := Ioo (height k / 2) (height k)
  let M := (rawOutward univ)⁻¹ • (ENNReal.ofReal (scale k)⁻¹ • positivePart (scale k))
  have h : M ≤ outwardY := by
    intro S
    unfold M
    rw [outwardY,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (outward_positive_le k S) _
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top outwardY B) (h B))
  have hb := height_pos k
  have ha := zero_lt_one.trans_le (scale_one_le k)
  have hs : B ⊆ Ioo 0 (Real.exp (scale k)) := fun _ hx => ⟨by linarith [hx.1],hx.2⟩
  simp only [M,positivePart,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (show MeasurableSet B from measurableSet_Ioo),inter_eq_left.mpr hs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (scale k)⁻¹),positivePart_constant]
  unfold B
  rw [← measureReal_def,Real.volume_real_Ioo,max_eq_left (by linarith)]
  change normalizer / _ ≤ normalizer * ((scale k)⁻¹ * ((height k ^ 2)⁻¹ * _))
  apply le_of_eq
  field_simp
  ring

theorem outward_spike (k : ℕ) (hk : 4 * shift ≤ height k) :
    normalizer / (2 * scale k * height k) ≤ outwardLaw.real {x | height k/4 < x} := by
  letI := outwardY_probability
  rw [measureReal_def,outwardLaw,Measure.map_apply (by fun_prop)
    (show MeasurableSet {x : ℝ | height k/4 < x} from measurableSet_lt measurable_const measurable_id)]
  refine (spike_mass k).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro x hx
  change height k / 4 < x - shift
  linarith only [hx.1,hk]

def trim (a x : ℝ) := if |x| ≤ a then x else 0

theorem trim_meas (a : ℝ) : Measurable (trim a) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const

theorem trim_bound {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |trim a x| ≤ a := by
  unfold trim; split <;> simp [*]

theorem trim_error {k : ℕ} (hk : 16000 ≤ scale k) :
    (∫ x : ℝ, |x - (trim (scale k) (x + shift) - shift)| ∂outwardLaw)
      ≤ normalizer * rawTailConstant / scale k := by
  have he (y : ℝ) :
      |y - shift - (trim (scale k) (y - shift + shift) - shift)| = remSize (scale k) y := by
    simp only [sub_add_cancel,sub_sub_sub_cancel_right,trim,remSize]
    split <;> simp
  change (∫ x : ℝ, |x - (trim (scale k) (x + shift) - shift)|
    ∂outwardY.map (fun y => y-shift)) ≤ _
  have hm := trim_meas (scale k)
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [he]
  rw [outwardY,integral_smul_measure,smul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (raw_tail_bound hk) normalizer_pos.le

end KacChapterSeven
