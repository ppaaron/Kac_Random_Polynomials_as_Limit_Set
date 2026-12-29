import KacChapterSeven.BlockTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- The normalization bound in (C.36). -/
theorem scale_distance {v h : ℝ} (hv : 1 ≤ v) (hh : 0 ≤ h) :
    (1 / √(v+h) - 1 / √v)^2 * v + (1 / √(v+h))^2 * h =
      2 * (1 - √(v / (v+h))) ∧ 2 * (1 - √(v / (v+h))) ≤ h := by
  have hp : 0 < v := zero_lt_one.trans_le hv
  have hq : 0 < v+h := by linarith
  rw [Real.sqrt_div hp.le]
  set a := √v
  set b := √(v+h)
  have ha : a^2 = v := Real.sq_sqrt hp.le
  have hb : b^2 = v+h := Real.sq_sqrt hq.le
  have ha' : 1 ≤ a := Real.one_le_sqrt.mpr hv
  have hb' : 1 ≤ b := Real.one_le_sqrt.mpr (by linarith)
  have hap := zero_lt_one.trans_le ha'
  have hbp := zero_lt_one.trans_le hb'
  constructor
  · rw [show h = b^2-a^2 by linarith only [ha,hb],← ha]
    field_simp
    ring
  · have he : 2 * (1 - a/b) = 2*h/(b*(b+a)) := by
      rw [show h = b^2-a^2 by linarith only [ha,hb]]
      field_simp
      ring
    rw [he,div_le_iff₀ (by positivity),mul_comm h]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hh

def standardizedChange (v h w z : ℝ) := (w+z)/√(v+h) - w/√v

theorem change_linear (v h w z : ℝ) :
    standardizedChange v h w z = (1/√(v+h) - 1/√v)*w + (1/√(v+h))*z := by
  unfold standardizedChange
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W H : Ω → ℝ} {v h : ℝ}

theorem change_moment (hw : MemLp W 2 P) (hz : MemLp H 2 P) (hi : IndepFun W H P)
    (h0 : (∫ ω, H ω ∂P) = 0) (hw2 : (∫ ω, W ω ^ 2 ∂P) = v)
    (hz2 : (∫ ω, H ω ^ 2 ∂P) = h) (hv : 1 ≤ v) (hh : 0 ≤ h) :
    (∫ ω, standardizedChange v h (W ω) (H ω) ^ 2 ∂P) = 2 * (1 - √(v / (v+h))) ∧
    (∫ ω, standardizedChange v h (W ω) (H ω) ^ 2 ∂P) ≤ h := by
  let a := 1/√(v+h) - 1/√v
  let b := 1/√(v+h)
  have he (ω : Ω) : standardizedChange v h (W ω) (H ω) ^ 2 =
      (a^2 * W ω ^ 2 + b^2 * H ω ^ 2) + (2*a*b)*(W ω*H ω) := by
    rw [change_linear]; unfold a b; ring
  have hw' := hw.integrable_sq.const_mul (a^2)
  have hz' := hz.integrable_sq.const_mul (b^2)
  have hi' : Integrable (fun ω => W ω * H ω) P := hw.integrable_mul hz
  have hm : (∫ ω, standardizedChange v h (W ω) (H ω) ^ 2 ∂P) =
      2 * (1 - √(v/(v+h))) := by
    simp_rw [he]
    have hsum : Integrable (fun ω => a^2 * W ω ^ 2 + b^2 * H ω ^ 2) P := hw'.add hz'
    rw [integral_add hsum (hi'.const_mul (2*a*b)),integral_add hw' hz',
      integral_const_mul,integral_const_mul,integral_const_mul,
      hi.integral_fun_mul_eq_mul_integral hw.1 hz.1,h0,hw2,hz2,mul_zero,mul_zero,add_zero]
    exact (scale_distance hv hh).1
  exact ⟨hm,hm.trans_le (scale_distance hv hh).2⟩

end KacChapterSeven
