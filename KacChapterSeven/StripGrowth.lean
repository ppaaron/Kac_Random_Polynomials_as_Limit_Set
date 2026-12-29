import KacChapterSeven.StripTransfer
import KacChapterSeven.GapGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem horizon_sqrt (m : ℕ) (C : ℝ) :
    ∀ᶠ n in atTop, C * logHorizon n ^ m ≤ Real.sqrt n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hu := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) (m*2) one_ne_zero).comp ht).const_mul (C^2)
  simp only [Function.comp_def,one_mul,add_neg_cancel_right,mul_zero] at hu
  filter_upwards [hu.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n h hn
  have hv : (C * logHorizon n ^ m)^2 ≤ (n:ℝ) := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at h
    rw [mul_pow,← pow_mul]
    exact h
  exact (le_abs_self _).trans (by rw [←Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hv)

theorem strip_approx_bound (r P : ℕ) (hp : r*3 < P) :
    ∀ᶠ n in atTop,
      3*(2*logHorizon n ^ basePower P + 2*(logHorizon n ^ P)⁻¹ * Real.sqrt n + 1)
        ≤ Real.sqrt n / (logHorizon n^r)^3 := by
  filter_upwards [horizon_sqrt (basePower P+r*3) 18,
    horizon_growth.eventually (eventually_ge_atTop 12)] with n h ht
  let T := logHorizon n
  have ht' : 1 ≤ T := by linarith only [show 12 ≤ T from ht]
  have hv : 12*(T^r)^3 ≤ T^P := by
    rw [←pow_mul]
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T^(r*3))).trans
    rw [mul_comm,←pow_succ]
    exact pow_le_pow_right₀ ht' hp
  have hq : 12*(T^P)⁻¹ * Real.sqrt n * (T^r)^3 ≤ Real.sqrt n := by
    have ht'' := horizon_pos n
    rw [show 12*(T^P)⁻¹ * Real.sqrt n * (T^r)^3 =
      Real.sqrt n * (12*(T^r)^3/T^P) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hv)
  have hw : 18*(T^basePower P)*(T^r)^3 ≤ Real.sqrt n := by
    rw [← pow_mul,mul_assoc,← pow_add]
    exact h
  have hx := mul_le_mul_of_nonneg_right (one_le_pow₀ ht' (n:=basePower P)) (by positivity : 0 ≤ (T^r)^3)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hw,hq,hx]

theorem strip_width (D : ℕ) {n : ℕ} (hn : 0 < n) (ht : 2 ≤ logHorizon n) :
    1 - logHorizon n ^ (2*D+2)/n ≤ Real.tanh (endSite D n) := by
  let T := logHorizon n
  have hp := horizon_pos n
  have he : Real.exp (-2*endSite D n) = T^(2*D)/n := by
    rw [show -2*endSite D n = ((2*D:ℕ):ℝ)*Real.log T - Real.log n by
          unfold T endSite; push_cast; ring,
        Real.exp_sub,Real.exp_nat_mul,Real.exp_log hp,Real.exp_log (by positivity)]
  have h := tanh_deficit (endSite D n)
  rw [he,← mul_div_assoc] at h
  have hh : 2*T^(2*D) ≤ T^(2*D+2) := by
    rw [mul_comm,pow_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [show 2 ≤ T from ht]) (by positivity)
  have hv := h.trans (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _))
  linarith only [hv]

end KacChapterSeven
