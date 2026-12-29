import KacLimitSet2611.GrowingBlockIntervalCertificate
import KacLimitSet2611.KacCouplingBlockScales

/-! Compare the early contribution with the interval length for a terminal
interval, or with the full horizon for an arbitrary interval. -/
open Filter Set Finset
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem log_nat_add_two_le_two_log {n : ℕ} (hn : 2≤n) :
    kacCouplingLog n ≤ 2*Real.log (n:ℝ) := by
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast hn
  have hpow : (n:ℝ)+2≤(n:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn₂) (show 0≤(n:ℝ)+1 by positivity)]
  unfold kacCouplingLog
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hpow

theorem growingBlockIntervalVariance_le_global {d : ℕ → ℕ} {r : ℝ} {N u x y : ℕ}
    (hy : y≤N) (h : (growingBlockStart d u:ℝ)≤Real.sqrt (N:ℝ)) :
    growingBlockIntervalVariance d r N u x y ≤
      Real.sqrt (N:ℝ)+((N:ℝ)+(d N:ℝ))*(d u:ℝ)^(r-1) := by
  unfold growingBlockIntervalVariance
  apply add_le_add
  · split <;> first | exact h | exact Real.sqrt_nonneg _
  · exact mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hy)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem growingBlockIntervalVariance_le_terminal {d : ℕ → ℕ} {r : ℝ} {N u x : ℕ}
    (hN : 4≤N) (hx : x≤N) (hStart : (growingBlockStart d u:ℝ)≤Real.sqrt (N:ℝ))
    (hQ : (d u:ℝ)^(r-1)≤1) :
    growingBlockIntervalVariance d r N u x N ≤ (d N:ℝ)+
      (N-x:ℕ)*((d u:ℝ)^(r-1)+2/Real.sqrt (N:ℝ)) := by
  let W := Real.sqrt (N:ℝ)
  let Q := (d u:ℝ)^(r-1)
  have hn₄ : (4:ℝ)≤N := by exact_mod_cast hN
  have hW : 0 < W := Real.sqrt_pos.mpr (by linarith only [hn₄])
  have hW₂ : W^2=(N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr : (2:ℝ) ≤ W := (Real.le_sqrt (by norm_num : 0≤(2:ℝ)) (Nat.cast_nonneg N)).mpr (by norm_num; exact hN)
  have hWn : 2*W≤(N:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right hr hW.le,hW₂]
  have hEarly : (if x < growingBlockStart d u then (growingBlockStart d u:ℝ) else 0) ≤
      (N-x:ℕ)*(2/W) := by
    split
    · rename_i hh
      have hx' : (x:ℝ)≤W := (Nat.cast_le.mpr hh.le).trans hStart
      refine hStart.trans ?_
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hW).mpr
      rw [Nat.cast_sub hx]
      nlinarith only [hW₂,hWn,hx']
    · positivity
  have hLate : ((N-x:ℕ)+(d N:ℝ))*Q ≤ (N-x:ℕ)*Q+(d N:ℝ) := by
    rw [add_mul]
    exact add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hQ) _
  unfold growingBlockIntervalVariance
  have h := add_le_add hEarly hLate
  change _ ≤ (d N:ℝ)+(N-x:ℕ)*(Q+2/W)
  linarith only [h,show (N-x:ℕ) * (Q+2/W) =
    ((N-x:ℕ):ℝ)*Q+((N-x:ℕ):ℝ)*(2/W) by rw [mul_add]]

theorem real_sqrt_add_le_sum_sqrt {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem eventually_const_mul_le_exp_rpow {C c r : ℝ} (hC : 0<C) (hc : 0<c) (hr : 0<r) :
    ∀ᶠ x : ℝ in atTop, C*x≤Real.exp (c*x^r) := by
  have h₁ := (isLittleO_log_rpow_atTop hr).bound (show 0<c/2 by positivity)
  have h₂ := ((tendsto_rpow_atTop hr).const_mul_atTop (show 0<c/2 by positivity)).eventually
    (eventually_ge_atTop (Real.log C))
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℝ)] with x hx₁ hx₂ hx
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  have hl : 0≤Real.log x := Real.log_nonneg hx
  have hp : 0≤x^r := Real.rpow_nonneg hx₀.le _
  simp only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg hp] at hx₁
  rw [←Real.exp_log (mul_pos hC hx₀),Real.log_mul hC.ne' hx₀.ne',Real.exp_le_exp]
  linarith only [hx₁,hx₂]

end KacLimitSet2611

