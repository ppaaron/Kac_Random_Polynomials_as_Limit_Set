import KacChapterSeven.WindowAnnuli

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem trim_log (A : ℝ) : ∀ᶠ n : ℕ in atTop, A*Real.log (Real.log n) ≤ gapTrim n := by
  filter_upwards [gapUnit_log A zero_lt_one,gapUnit_growth.eventually (eventually_ge_atTop 1)]
    with n hn hu
  rw [one_mul] at hn
  exact hn.trans (le_self_pow₀ hu (by decide : 10 ≠ 0))

theorem trim_growth : Tendsto gapTrim atTop atTop :=
  (tendsto_pow_atTop (by decide : (10:ℕ) ≠ 0)).comp gapUnit_growth

theorem trim_exp (C D : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ Real.exp (gapTrim n-D) := by
  filter_upwards [trim_log 2,tendsto_log_natCast_atTop.eventually
    (eventually_ge_atTop (C*Real.exp D)),eventually_gt_atTop 1] with n ht hn hp
  have h := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hp)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (Real.exp_le_exp.mpr ht)
  rw [two_mul,Real.exp_add,Real.exp_log h]
  linarith only [mul_le_mul_of_nonneg_right hn h.le]

theorem admissible_annuli {L ρ : ℝ} (hL : 30 ≤ L) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ k j, InsideGap L (gapTrim n) n k j →
      2 ≤ cellStart L k j ∧ ∀ p ∈ windowAnnuli (cellStart L k j), inAnnulusRange n p ρ := by
  filter_upwards [trim_growth.eventually (eventually_ge_atTop 6),
    trim_exp 16 7,trim_exp (16*32768*ρ) 0, (tendsto_log_natCast_atTop.const_mul_atTop hr).eventually
      (eventually_ge_atTop 16),tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 1),
      eventually_gt_atTop 1] with n hh he ht hb hl hn k j hj
  obtain ⟨h₁,h₂⟩ := hj.bounds hL
  have ha : 2 ≤ cellStart L k j := by linarith
  refine ⟨ha,?_⟩
  intro p hp
  obtain ⟨hx,hy⟩ := window_annuli_scale ha hp
  have hc : 16*Real.log n ≤ (2:ℝ)^p :=
    he.trans ((Real.exp_le_exp.mpr (by linarith)).trans hx)
  refine ⟨by linarith,by linarith [Real.log_le_self (x:=Real.log n) (by linarith)],?_⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hg : (gridCap ρ n:ℝ) ≤ ρ*Real.log n := by
    have := Real.log_natCast_nonneg n
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ*Real.log n/8)).le.trans (by linarith)
  rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 16)) hg
    (by positivity) (by positivity)).trans ?_
  rw [sub_zero] at ht
  have hs := (Real.exp_le_exp.mpr h₂).trans_eq (Real.exp_log hn')
  rw [Real.exp_add] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left ht (Real.exp_pos (2*cellStart L k j)).le]

end KacChapterSeven
