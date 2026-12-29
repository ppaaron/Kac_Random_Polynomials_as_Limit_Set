import KacLimitSet2611.KacLogCoordinateJets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Peak estimates for the weighted derivative kernels. The upper bound uses
only the size of the finite support, and the lower bound is quadratic in
the displacement from the peak. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def kacLogDerivativePeak (q : ℕ) : ℝ := (q:ℝ)^q*Real.exp (-(q:ℝ))

theorem kacLogDerivativePeak_pos (q : ℕ) : 0 < kacLogDerivativePeak q := by
  cases q with
  | zero => simp [kacLogDerivativePeak]
  | succ q => exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _) (Real.exp_pos _)

theorem pow_mul_exp_neg_le_logDerivativePeak {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    x^q*Real.exp (-x) ≤ kacLogDerivativePeak q := by
  by_cases hq : q=0
  · subst q
    simp only [kacLogDerivativePeak,Nat.cast_zero,pow_zero,neg_zero,Real.exp_zero,one_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  by_cases hz : x=0
  · simp only [hz,zero_pow hq,zero_mul]
    exact (kacLogDerivativePeak_pos q).le
  have hx₀ : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  apply (Real.log_le_log_iff (mul_pos (pow_pos hx₀ _) (Real.exp_pos _))
    (kacLogDerivativePeak_pos q)).mp
  unfold kacLogDerivativePeak
  rw [Real.log_mul (pow_ne_zero _ hx₀.ne') (Real.exp_ne_zero _),
    Real.log_mul (pow_ne_zero _ hq₀.ne') (Real.exp_ne_zero _),
    Real.log_exp,Real.log_exp,Real.log_pow,Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (div_pos hx₀ hq₀)
  rw [Real.log_div hx₀.ne' hq₀.ne'] at h
  have hl := mul_le_mul_of_nonneg_left h hq₀.le
  have he : (q:ℝ)*(x/(q:ℝ)-1)=x-(q:ℝ) := by field_simp [hq₀.ne']
  linarith only [hl,he]

private theorem sub_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u-u^2 ≤ Real.log (1+u) := by
  have h : 0 < 1+u := by linarith only [hu]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hlog
  have hs : u-u^2 ≤ 1-(1+u)⁻¹ := by
    rw [inv_eq_one_div]
    field_simp [h.ne']
    nlinarith only [mul_nonneg hu (sq_nonneg u)]
  exact hs.trans (by linarith only [hlog])

theorem logDerivativePeak_mul_exp_sq_le {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : (q:ℝ) ≤ x) :
    kacLogDerivativePeak q*Real.exp (-((x-(q:ℝ))^2/(q:ℝ))) ≤ x^q*Real.exp (-x) := by
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hx₀ : 0 < x := hq₀.trans_le hx
  let u := (x-(q:ℝ))/(q:ℝ)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx) hq₀.le
  have h := sub_sq_le_log_one_add hu
  have hu' : 1+u=x/(q:ℝ) := by unfold u; field_simp [hq₀.ne']; ring
  rw [hu',Real.log_div hx₀.ne' hq₀.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h hq₀.le
  have he : (q:ℝ)*(u-u^2)=(x-(q:ℝ))-(x-(q:ℝ))^2/(q:ℝ) := by unfold u; field_simp [hq₀.ne']
  rw [he] at hmul
  apply (Real.log_le_log_iff (mul_pos (kacLogDerivativePeak_pos q) (Real.exp_pos _))
    (mul_pos (pow_pos hx₀ _) (Real.exp_pos _))).mp
  rw [Real.log_mul (kacLogDerivativePeak_pos q).ne' (Real.exp_ne_zero _),Real.log_exp]
  unfold kacLogDerivativePeak
  rw [Real.log_mul (pow_ne_zero _ hq₀.ne') (Real.exp_ne_zero _),Real.log_exp,
    Real.log_mul (pow_ne_zero _ hx₀.ne') (Real.exp_ne_zero _),Real.log_exp,
    Real.log_pow,Real.log_pow]
  linarith only [hmul]

theorem kacLogDerivativePeak_add_le (q l : ℕ) :
    kacLogDerivativePeak (q+l) ≤ ((q+l:ℕ):ℝ)^l*kacLogDerivativePeak q := by
  unfold kacLogDerivativePeak at ⊢
  rw [pow_add]
  calc
    _ = ((q+l:ℕ):ℝ)^l*(((q+l:ℕ):ℝ)^q*Real.exp (-((q+l:ℕ):ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_mul_exp_neg_le_logDerivativePeak (Nat.cast_nonneg _) q) (pow_nonneg (Nat.cast_nonneg _) _)

noncomputable def kacLogDerivativeScale (F : Finset ℕ) (t : ℝ) (q : ℕ) : ℝ :=
  Real.sqrt (∑ j ∈ F,(kacLogDerivativeWeight t q j)^2)

theorem pow_mul_kacLogDerivativeScale_le (F : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) :
    t^q*kacLogDerivativeScale F t q ≤ Real.sqrt (F.card:ℝ)*kacLogDerivativePeak q := by
  have hsq : 0 ≤ ∑ j ∈ F,(kacLogDerivativeWeight t q j)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg ht _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (kacLogDerivativePeak_pos q).le)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hsq,Real.sq_sqrt (Nat.cast_nonneg _),Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ F,(kacLogDerivativePeak q)^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [←mul_pow,kacLogDerivativeWeight,←mul_assoc,←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      simpa only [neg_mul] using pow_mul_exp_neg_le_logDerivativePeak (mul_nonneg ht (Nat.cast_nonneg j)) q
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end KacLimitSet2611
