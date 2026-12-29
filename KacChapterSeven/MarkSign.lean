import KacChapterSeven.MarkDominates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def restoredEval (w m : ℝ) (Y : Path) (n : ℕ) (σ p : ℝ) (v : Path × Path) :=
  kacEval (restored w m Y v) n (σ*markPoint p)

theorem restoredEval_meas (w m : ℝ) (Y : Path) (n : ℕ) (σ p : ℝ) :
    Measurable (restoredEval w m Y n σ p) := by
  have h : Measurable (restored w m Y) :=
    (measurable_restore w m).comp (measurable_const.prodMk measurable_id)
  unfold restoredEval kacEval
  exact Finset.measurable_fun_sum _ (fun i _ => (h.eval (a:=i)).mul_const _)

theorem pad_abel :
    ∀ᶠ K in atTop, ∀ n : ℕ, n < 2*K → abelCost K n + 4 ≤ padScale K^(5*basePower 1+4+1) := by
  filter_upwards [log_le_pad,padScale_growth.eventually (eventually_ge_atTop 3000)]
    with K hl ha n hn
  have h : 1 ≤ padScale K := by linarith only [ha]
  let e := 5*basePower 1+4
  have he : 1 ≤ padScale K^e := one_le_pow₀ h
  have h₁ : padU K ≤ 2*padScale K^e := by
    unfold padU
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Nat.le_add_right _ _)) (by norm_num)
  have h₂ : padE K ≤ padScale K^e := (inv_le_one_of_one_le₀ (one_le_pow₀ h)).trans he
  have h₃ : logHorizon n ≤ padScale K^e :=
    ((Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hn.le) _)).trans
      hl).trans (pow_le_pow_right₀ h (Nat.le_add_left _ _))
  change _ ≤ padScale K^(e+1)
  rw [pow_succ]
  unfold abelCost
  linarith only [h₁,h₂,h₃,he,mul_le_mul_of_nonneg_left ha (zero_le_one.trans he)]

def Ambient (K n : ℕ) (m a b : ℝ) (X : Path) :=
  1 ≤ a ∧ a ≤ padScale K^4 ∧ |b-m| ≤ (K:ℝ)^(-(3/4):ℝ) ∧
    ∀ i ≤ n, |rawBackground a b X i| ≤ padScale K^4

theorem mark_sign {u : ℝ} (hu : fraction < u) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, n < 2*K → ∀ m a b X g,
      Ambient K n m a b X → gaussianMatch K n X g → signedRootPrefix n g →
      ∀ σ : ℝ, |σ|=1 → ∀ p : ℝ, 0 < p → p ≤ (K:ℝ)^(-u) →
      winnerGivesSign (n+1) p (p*padScale K) σ {x | (K:ℝ)^(1/4:ℝ) ≤ hitMass n w x}
        (restoredEval w m (rawBackground a b X) n σ p) := by
  have hu' : 0 < u := by unfold fraction at hu; linarith
  filter_upwards [large_amplitude hu (4+(5*basePower 1+4+1)),pad_abel,
    nat_power_small (neg_neg_of_pos hu') (by norm_num : (0:ℝ)<0.5),eventually_gt_atTop 0]
    with K h hl hk hk' w hw n hn m a b X g hX hm hg σ hσ p hp hp'
  obtain ⟨ha,ha',hb,hY⟩ := hX
  obtain ⟨hz,hc⟩ := h w hw p hp hp'
  have ht : 0 ≤ abelCost K n := by
    have := horizon_pos n
    unfold abelCost padU padE padScale
    positivity
  apply restored_sign hm hg hY (by positivity) (hw.pos hk') hp
    (hp'.trans_lt (hk.trans_lt (by norm_num))) hσ hz
  apply lt_of_le_of_lt _ hc
  rw [pow_add,abs_of_pos (zero_lt_one.trans_le ha)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl n hn) (by positivity))
  rw [mul_add _ (abelCost K n),mul_comm _ (4:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right ha' ht)
    (sqrt_offset hk' hn hu hp' hb (ha.trans ha'))

end KacChapterSeven
