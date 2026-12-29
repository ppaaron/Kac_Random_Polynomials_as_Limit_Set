import KacChapterSeven.IntervalCoupling
import KacChapterSeven.CharProduct

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def BoundedUnit (T : ℝ) (ν : Measure ℝ) :=
  (∀ᵐ x ∂ν, |x| ≤ T^2) ∧ (∫ x, x ∂ν) = 0 ∧ (∫ x, x^2 ∂ν) = 1

theorem bounded_third {T : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : BoundedUnit T ν) :
    Integrable (fun x => |x|^3) ν ∧ third ν ≤ T^2 := by
  have hi := (memLp_two_of_second_moment_one (μ := ν) measurable_id h.2.2).integrable_sq
  have hh : ∀ᵐ x ∂ν, |x|^3 ≤ T^2 * x^2 := by
    filter_upwards [h.1] with x hx
    rw [pow_succ',sq_abs]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have ht : Integrable (fun x => |x|^3) ν := by
    apply (hi.const_mul (T^2)).mono' (by fun_prop)
    filter_upwards [hh] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hx
  refine ⟨ht, (integral_mono_ae ht (hi.const_mul (T^2)) hh).trans_eq ?_⟩
  rw [integral_const_mul]
  simp only [id_eq,h.2.2,mul_one]

def polyBlock (T : ℝ) (w : ℕ) := ⌈(T^4 * (T^w)^4)^2⌉₊

theorem polyBlock_size {T : ℝ} (hT : 2 ≤ T) (w : ℕ) :
    0 < polyBlock T w ∧ T^2 ≤ Real.sqrt (polyBlock T w) ∧
      (polyBlock T w:ℝ) ≤ 2*T^(8+8*w) := by
  have hp : 0 < T := by linarith
  have ht : 1 ≤ T := by linarith
  have hs : (T^4 * (T^w)^4)^2 = T^(8+8*w) := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm w,pow_add]
  refine ⟨Nat.ceil_pos.mpr (by positivity),Real.le_sqrt_of_sq_le
    (le_trans ?_ (Nat.le_ceil _)),?_⟩
  · rw [← pow_mul,hs]
    exact pow_le_pow_right₀ ht (by omega)
  · rw [polyBlock,hs]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ T^(8+8*w) by positivity),
      one_le_pow₀ ht (n:=8+8*w)]

theorem polyBlock_scale {T : ℝ} (hT : 2 ≤ T) (w : ℕ) {R : ℝ} (hR : R ≤ 2*T^2) :
    R * (polyBlock T w:ℝ)^(-(1:ℝ)/2) ≤ Real.exp (-(w*Real.log T))^4 := by
  have ht : 0 < T := by linarith
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr (polyBlock_size hT w).1
  have hh : T^4 * (T^w)^4 ≤ Real.sqrt (polyBlock T w) :=
    Real.le_sqrt_of_sq_le (Nat.le_ceil _)
  rw [neg_div,Real.rpow_neg hd.le,← Real.sqrt_eq_rpow,Real.exp_neg,Real.exp_nat_mul,
    Real.exp_log ht,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity)
      (by positivity),one_mul]
  have he : 2*T^2 ≤ T^4 := by nlinarith [sq_nonneg (T^2-2)]
  exact (mul_le_mul_of_nonneg_right (hR.trans he) (by positivity)).trans hh

end KacChapterSeven
