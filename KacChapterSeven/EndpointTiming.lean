import KacChapterSeven.EndpointSection

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def endpointHeight (ρ : ℝ) (n : ℕ) := ⌈ρ*Real.log n⌉₊
def endpointTime (ρ : ℝ) (n : ℕ) := (endpointHeight ρ n:ℝ)/(4*n)

theorem log_squared_eventually {B : ℝ} (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, B*(Real.log n)^2 ≤ n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (by positivity : 0 < 1/B))] with n hn
  simp only [Real.rpow_one,Real.rpow_two,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log n)),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hn
  apply (mul_le_mul_of_nonneg_left hn hb.le).trans_eq
  field_simp

theorem endpoint_timing {ρ : ℝ} (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, 0 < endpointTime ρ n ∧ endpointTime ρ n ≤ 1/8 ∧
      endpointTime ρ n*n = endpointHeight ρ n/4 ∧ Real.log (Real.log n) ≤ (endpointTime ρ n)⁻¹ := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_squared_eventually (by positivity : 0 < ρ+1),
    ht.eventually (eventually_ge_atTop 3),eventually_ge_atTop 1] with n hn h h₁
  change 3 ≤ Real.log n at h
  let H : ℝ := endpointHeight ρ n
  have hH : ρ*Real.log n ≤ H := Nat.le_ceil _
  have hH' : H < ρ*Real.log n+1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hu : H*Real.log n ≤ n := by
    linarith only [hn,h,mul_le_mul_of_nonneg_right hH'.le (show 0 ≤ Real.log n by linarith),
      show Real.log n ≤ (Real.log n)^2 by nlinarith only [h]]
  have hv : 3*H ≤ n := le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h hp.le) hu
  have he : endpointTime ρ n*n = H/4 := by change H/(4*n)*n = H/4; field_simp
  have hp' : 0 < endpointTime ρ n := div_pos hp (by positivity)
  refine ⟨hp',?_,he,?_⟩
  · change H/(4*n) ≤ 1/8
    rw [div_le_iff₀ (by positivity)]
    linarith
  · apply (Real.log_le_self (by linarith : 0 ≤ Real.log n)).trans
    change Real.log n ≤ (H/(4*n))⁻¹
    rw [inv_div,le_div_iff₀ hp]
    linarith

end KacChapterSeven
