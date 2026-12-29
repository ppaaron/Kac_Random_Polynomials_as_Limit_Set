import KacChapterSeven.PrefixEnvelope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

variable {P : ℝ[X]} {s W J R σ : ℝ} {d e : ℕ} {p : MarkIndex}
variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.step_cost (hs : s ∈ Icc (1/3) (3*groupLength M)) :
    4*(r:ℝ)^3*L*Real.exp (2*s)+L*s ≤ Real.exp (8*gapTrim n) := by
  let H := gapTrim n
  have hH : 100 ≤ H := by unfold H; linarith only [h.trim,h.big]
  have he : H ≤ Real.exp H := by linarith only [Real.add_one_le_exp H]
  have hr : (r:ℝ) ≤ Real.exp H := by
    rw [←Real.log_le_log_iff (by linarith only [h.size.r_ge]) (Real.exp_pos _),Real.log_exp]
    unfold H
    linarith only [h.scale.trim,h.size.level]
  have hu : s ≤ H := by
    unfold H
    linarith only [h.size.height,h.scale.trim,h.size.level,hs.2]
  have hl := h.trim.trans he
  have hp := mul_le_mul hl (hu.trans he) (by linarith only [hs.1]) (Real.exp_pos _).le
  have hk : 4*(r:ℝ)^3*L*Real.exp (2*s) ≤ Real.exp (7*H) := by
    have ht : 0 < L := by linarith only [h.big]
    refine (mul_le_mul (mul_le_mul (mul_le_mul (by linarith only [he,hH] : 4 ≤ Real.exp H)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3) (by positivity) (by positivity))
        hl ht.le (by positivity)) (Real.exp_le_exp.mpr (by linarith only [hu] : 2*s ≤ 2*H))
        (by positivity) (by positivity)).trans_eq ?_
    rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,Nat.cast_ofNat]
    congr 1
    ring
  rw [←Real.exp_add] at hp
  have hv := hp.trans (Real.exp_le_exp.mpr (by linarith only [hH] : H+H ≤ 7*H))
  change _ ≤ Real.exp (8*H)
  rw [show 8*H = 7*H+H by ring,Real.exp_add]
  linarith only [hk,hv,mul_le_mul_of_nonneg_left
    (by linarith only [he,hH] : 2 ≤ Real.exp H) (Real.exp_pos (7*H)).le]

theorem ErrorSetup.kernel_envelope (hk : KernelBound P L s W (windowWidth M r L) r e)
    (hs : s ∈ Icc (1/3) (3*groupLength M)) (j : ℕ) :
    |kernelVal P L s (j/m i)| ≤ W*Real.exp (10*gapTrim n)*
        Real.exp (-2*renorm (m i) (1+windowWidth M r L) j) ∧
    |kernelVal P L s ((↑(j+1:ℕ):ℝ)/m i)-kernelVal P L s (j/m i)| ≤ W*Real.exp (10*gapTrim n)*
        Real.exp (-2*renorm (m i) (1+windowWidth M r L) j)/m i := by
  have hy := zero_le_one.trans h.width.1
  have hw := h.positive i
  have hj : 0 ≤ (j:ℝ)/m i := by positivity
  have hH := h.scale.hh
  have hl : L ≤ m i := h.trim.trans ((by linarith only [Real.add_one_le_exp (4*gapTrim n),hH] :
    gapTrim n ≤ Real.exp (4*gapTrim n)).trans (h.scale.scales h.par).1)
  unfold renorm
  rw [kernel_abs,Nat.cast_add,Nat.cast_one,add_div]
  constructor
  · refine (hk.tilt h.scale.large hy hj).trans ?_
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hH])) hk.nn
  refine (hk.step (by have := h.scale.base; omega) h.scale.large (by linarith only [hs.1])
    hy hj hl).trans (div_le_div_of_nonneg_right ?_ hw.le)
  refine (mul_le_mul_of_nonneg_right (h.step_cost hs) (mul_nonneg hk.nn (Real.exp_pos _).le)).trans ?_
  rw [mul_left_comm,mul_assoc W (Real.exp (10*gapTrim n)),←Real.exp_add,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hH])) hk.nn

end KacChapterSeven
