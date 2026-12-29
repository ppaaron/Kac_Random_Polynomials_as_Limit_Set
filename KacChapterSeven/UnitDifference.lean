import KacChapterSeven.UnitStages
import KacChapterSeven.LayerDistance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem integral_sq_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ x, (X x - Y x)^2 ∂P) =
      (∫ x, X x^2 ∂P) + (∫ x, Y x^2 ∂P) - 2 * ∫ x, X x * Y x ∂P := by
  have hs : Integrable (fun x => X x^2 + Y x^2) P := hX.integrable_sq.add hY.integrable_sq
  have hm : Integrable (fun x => X x * Y x) P := hX.integrable_mul hY
  simp_rw [show ∀ x, (X x - Y x)^2 = X x^2 + Y x^2 - 2 * (X x * Y x) from fun x => by ring]
  rw [integral_sub hs (hm.const_mul _),integral_add hX.integrable_sq hY.integrable_sq,integral_const_mul]

def gain (h : Path) (s : ℕ) (w : LayerSpace) := unitValue h (s+1) w - unitValue h s w

theorem gain_meas (h : Path) (s : ℕ) : Measurable (gain h s) :=
  (measurable_unit h (s+1)).sub (measurable_unit h s)

variable {h L : Path} (hp : SparseParameters h L)
include hp

theorem gain_mem (s : ℕ) : MemLp (gain h s) 2 (layerSpaceLaw h L) :=
  (unit_mem hp _).sub (unit_mem hp _)

theorem gain_mean (s : ℕ) : (∫ x, gain h s x ∂layerSpaceLaw h L) = 0 := by
  letI := layerSpace_probability hp
  unfold gain
  rw [integral_sub ((unit_mem hp _).integrable (by norm_num))
      ((unit_mem hp _).integrable (by norm_num)), unit_mean hp, unit_mean hp,sub_zero]

theorem gain_square (s : ℕ) : (∫ x, gain h s x ^ 2 ∂layerSpaceLaw h L) ≤ h s := by
  have hv : Vstage h (s+1) = Vstage h s + h s := by simp [Vstage,Finset.sum_range_succ,add_assoc]
  have hi := stage_diff_square hp s
  rw [integral_sq_difference (stage_mem hp (s+1)) (stage_mem hp s),
      stage_square_integral hp,stage_square_integral hp,hv] at hi
  have hc : (∫ x, stageValue (s+1) x * stageValue s x ∂layerSpaceLaw h L) = Vstage h s := by
    linarith only [hi]
  have hv' := zero_lt_one.trans_le (Vstage_lower hp s)
  have hh : (∫ x, unitValue h (s+1) x * unitValue h s x ∂layerSpaceLaw h L) =
      √(Vstage h s / (Vstage h s + h s)) := by
    simp only [unitValue,div_mul_div_comm]
    rw [integral_div,hc,hv,Real.sqrt_div hv'.le]
    have ha := Real.sq_sqrt hv'.le
    have hb : 0 < Vstage h s + h s := add_pos hv' (step_h hp s).1
    field_simp
    linarith only [ha]
  unfold gain
  rw [integral_sq_difference (unit_mem hp (s+1)) (unit_mem hp s),
    unit_square hp,unit_square hp,hh]
  linarith only [(scale_distance (Vstage_lower hp s) (step_h hp s).1.le).2]

end KacChapterSeven
