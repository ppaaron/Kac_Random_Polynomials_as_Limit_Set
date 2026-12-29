import KacChapterSeven.LogBlock

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem horizon_growth : Tendsto logHorizon atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (g := fun n => (n:ℝ)+2) (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)

def probe (P : ℕ) := 128 * (P+2)

theorem probe_growth (P : ℕ) :
    Tendsto (fun n => (probe P:ℝ) * Real.log (logHorizon n)) atTop atTop :=
  (Real.tendsto_log_atTop.comp horizon_growth).const_mul_atTop (by unfold probe; positivity)

def logVariance (A : ℝ) (P : ℕ) (n : ℕ) :=
  A * Real.exp (-((probe P:ℝ)*Real.log (logHorizon n))/64)

theorem logSlope {A : ℝ} (hA : 0 < A) (P : ℕ) : ∀ᶠ n : ℕ in atTop,
    blockSlope (logVariance A P n) n ≤ ((logHorizon n)^P)⁻¹ := by
  filter_upwards [horizon_growth.eventually (eventually_ge_atTop 1),
    horizon_growth.eventually (eventually_ge_atTop (32*A))] with n hn ha
  let T := logHorizon n
  have ht := horizon_pos n
  have he : logVariance A P n = A * ((T^(P+2))^2)⁻¹ := by
    rw [logVariance,neg_div,Real.exp_neg,
      show (probe P:ℝ)*Real.log (logHorizon n)/64 = ↑((P+2)*2:ℕ)*Real.log T by
        unfold probe T; push_cast; ring,Real.exp_nat_mul,Real.exp_log ht,pow_mul]
  rw [blockSlope,he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by unfold T; positivity),Real.sq_sqrt ht.le,inv_pow]
  change 2^2*(8*(A*((T^(P+2))^2)⁻¹))*T ≤ ((T^P)^2)⁻¹
  have hh : 32*A ≤ T^3 := ha.trans (by simpa using
    (pow_le_pow_right₀ hn (by norm_num : 1 ≤ 3)))
  rw [pow_add]
  have hp : 0 < T := ht
  field_simp
  linarith

theorem logOffset {A : ℝ} (hA : 0 < A) (P : ℕ) : ∀ᶠ n : ℕ in atTop,
    blockOffset (logVariance A P n) (2*logHorizon n)
      (polyBlock (logHorizon n) (probe P)) n ≤ logHorizon n ^ (11+8*probe P) := by
  filter_upwards [logSlope hA P,horizon_growth.eventually (eventually_ge_atTop 1000)] with n hs hn
  let T := logHorizon n
  let d := polyBlock T (probe P)
  have ht : 1 ≤ T := by unfold T; linarith
  have hd := polyBlock_size (show 2 ≤ T by linarith [show 1000 ≤ T from hn]) (probe P)
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  have h₂ : Real.sqrt d ≤ (d:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith⟩
  have h₃ := hs.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ht))
  have hh : 1000 ≤ T := hn
  rw [blockOffset]
  calc
    _ ≤ (2*(2*T)+256)*(d*T) + d := add_le_add le_rfl
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) h₃).trans h₂)
    _ ≤ 10*T^2 * d := by
      rw [show (2*(2*T)+256)*(d*T) + d = ((2*(2*T)+256)*T+1)*d by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    _ ≤ 10*T^2 * (2*T^(8+8*probe P)) :=
      mul_le_mul_of_nonneg_left hd.2.2 (by positivity)
    _ = (20*T^2)*T^(8+8*probe P) := by ring
    _ ≤ T^3*T^(8+8*probe P) := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg T) (show 0 ≤ T-20 by linarith)]) (by positivity)
    _ = _ := by rw [← pow_add, show 3+(8+8*probe P) = 11+8*probe P by omega]

end KacChapterSeven
