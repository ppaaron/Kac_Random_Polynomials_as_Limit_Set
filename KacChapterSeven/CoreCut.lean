import KacChapterSeven.FiniteJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def coreCut (n : ℕ) := ⌊(n:ℝ) / logHorizon n ^ 12⌋₊

theorem coreCut_lower :
    ∀ᶠ n in atTop, 100*logHorizon n*Real.sqrt n ≤ (coreCut n:ℝ)+1 := by
  filter_upwards [horizon_sqrt 13 100] with n hn
  have hp := horizon_pos n
  apply le_trans _ (Nat.lt_floor_add_one _).le
  rw [le_div_iff₀ (by positivity)]
  have hv := mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg (n:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hv
  linarith only [hv]

theorem coreCut_growth : Tendsto coreCut atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [coreCut_lower,horizon_growth.eventually (eventually_ge_atTop 1),
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop ((i:ℝ)+1))] with n hn ht hi
  apply Nat.cast_le (α:=ℝ) |>.mp
  have hs : (i:ℝ)+1 ≤ Real.sqrt n := hi
  have h := le_mul_of_one_le_left (Real.sqrt_nonneg (n:ℝ)) (show 1 ≤ 100*logHorizon n by linarith)
  linarith only [hs,h,hn]

theorem coreCut_upper {n : ℕ} (ht : 2 ≤ logHorizon n) :
    ((coreCut n:ℝ) * logHorizon n ^ 12 ≤ n) ∧ (coreCut n:ℝ) * 2 ≤ n := by
  have hp := horizon_pos n
  have h : (coreCut n:ℝ) ≤ (n:ℝ)/logHorizon n ^ 12 := Nat.floor_le (by positivity)
  have hv := (le_div_iff₀ (by positivity)).mp h
  have hu : 2 ≤ logHorizon n ^ 12 := ht.trans (by
    simpa using pow_le_pow_right₀ (show 1 ≤ logHorizon n by linarith) (by decide : 1 ≤ 12))
  exact ⟨hv,(mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans hv⟩

theorem coreCut_geometry {n : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ logHorizon n)
    (hm : 2 ≤ coreCut n) : endSite 10 n ≤ gaussianFiniteCoreEndpoint (coreCut n) := by
  let T := logHorizon n
  let m := coreCut n
  have hp : 0 < T := horizon_pos n
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hv : (n:ℝ) ≤ (m:ℝ)*T^13 := by
    have h₁ := (div_lt_iff₀ (by positivity : 0 < T^12)).mp (Nat.lt_floor_add_one ((n:ℝ)/T^12))
    have h₂ : (m:ℝ)+1 ≤ m*T := by nlinarith only [show 2 ≤ T from ht,hm']
    rw [show 13=1+12 by decide,pow_add,pow_one,← mul_assoc]
    exact h₁.le.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  have hlog := Real.log_le_log (by positivity : 0 < (n:ℝ)) hv
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  have hmn : (m:ℝ) ≤ n := by linarith only [show (m:ℝ)*2 ≤ n from (coreCut_upper ht).2,hm']
  have hu : Real.log (Real.log m) ≤ Real.log T :=
    Real.log_le_log (Real.log_pos (by linarith only [hm']))
      ((Real.log_le_log (by positivity) hmn).trans (horizon_compare hn).1)
  have hl := Real.log_nonneg (show 1 ≤ T by linarith only [show 2 ≤ T from ht])
  change Real.log n / 2 - (↑(10:ℕ):ℝ)*Real.log T ≤ Real.log m/2 - Real.log (Real.log m)
  push_cast at hlog ⊢
  linarith only [hu,hl,hlog]

end KacChapterSeven
