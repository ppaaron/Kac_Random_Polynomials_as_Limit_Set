import KacChapterSeven.RestorationCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem size_recovered {K n M : ℕ} {X : Path} {w m a b : ℝ} {z : Path × Path}
    (hk : 4 ≤ padScale K) (hM : 4*padScale K^4 ≤ (M:ℝ)+1)
    (hX : Ambient K n m a b X) (hw : 0 < w) (hm : |m| ≤ padScale K^4)
    (hz : ∀ i, 0 < z.1 i) (hu : ∀ i, |z.2 i|=1) (hb : z.1 ∉ budgetFailure K n M w) :
    ∀ i ≤ n, |scaledMarks w m a (rawBackground a b X) z i| ≤ (M:ℝ)+1 := by
  intro i hi
  have ha : 1 ≤ padScale K := by linarith
  have hv : clockBudget w (lateWeight K M) (n+1) z.1 < 1 :=
    not_le.mp (fun e => hb (Or.inr e))
  have h := (budget_under hw (lateWeight_pos _ _) hv).2 i (Nat.lt_succ_of_le hi)
  rw [lateWeight,div_mul_eq_mul_div,div_lt_one (by positivity)] at h
  have h₁ : 2 ≤ padScale K^10 := le_trans (by norm_num : (2:ℝ) ≤ 4) (hk.trans
    (le_self_pow₀ ha (by decide)))
  apply (scaled_size ha hX hw hm hz hu hi).trans
  linarith only [hM,h,mul_le_mul_of_nonneg_right h₁ (markAmplitude_pos hw (hz i)).le]

theorem budget_cost {K n M : ℕ} {X : Path} {w m a b : ℝ} {z : Path × Path}
    (hk : 4 ≤ padScale K) (hM : M ≤ n) (hX : Ambient K n m a b X) (hw : 0 < w)
    (hz : ∀ i, 0 < z.1 i) (hu : ∀ i, |z.2 i|=1) (hb : z.1 ∉ budgetFailure K n M w)
    (hs : |b-m| * (∑ i ∈ Finset.range (M+1), 1 / Real.sqrt ((i:ℝ)+1)) ≤ padE K/2) :
    earlyCost M X (scaledMarks w m a (rawBackground a b X) z) ≤ padE K := by
  have ha : 1 ≤ padScale K := by linarith
  have hv : clockBudget w (earlyWeight K) (M+1) z.1 < 1 :=
    not_le.mp (fun e => hb (Or.inl e))
  have h := (budget_under hw (earlyWeight_pos _) hv).1
  have he : (3*padScale K^4)*(padScale K^10)⁻¹ ≤ padE K/2 := by
    have hp := zero_lt_one.trans_le ha
    unfold padE
    field_simp
    nlinarith only [hk]
  let T := (3*padScale K^4)*(padScale K^10)⁻¹
  have hu' := mul_le_of_le_one_right (by unfold T; positivity : 0 ≤ T) h.le
  apply le_trans _ (show padE K/2 + padE K/2 ≤ padE K from (add_halves _).le)
  apply le_trans _ (add_le_add hs (hu'.trans he))
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hM
  apply (div_le_div_of_nonneg_right (scaled_error ha hX hw hz hu hi') (by positivity)).trans_eq
  unfold T earlyWeight
  have hp := zero_lt_one.trans_le ha
  field_simp

theorem budget_recovery {r : ℝ} (hr : 0.99 < r) (hr' : r < fraction) (m : ℝ) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, K ≤ n → ∀ a b X, Ambient K n m a b X →
      ∀ z : Path × Path, (∀ i, 0 < z.1 i) → (∀ i, |z.2 i|=1) →
      z.1 ∉ budgetFailure K n (powerCount r K) w →
      recovered K n (powerCount r K) X (scaledMarks w m a (rawBackground a b X) z) := by
  have hr₁ : 1/2 < r := by linarith
  have hr₂ : r < 1 := hr'.trans (by norm_num [fraction])
  filter_upwards [shift_budget,short_cut_size hr₁ hr₂,padScale_growth.eventually
    (eventually_ge_atTop (max 4 |m|)),padScale_subpower 5 (by linarith : 0 < r),
    eventually_gt_atTop 0] with K hs hM ha hp hk w hw n hn a b X hX z hz hu hb
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  have h₃ : 4*padScale K^4 ≤ (powerCount r K:ℝ)+1 := by
    apply le_trans _ (hp.trans (Nat.lt_floor_add_one _).le)
    rw [pow_succ (padScale K) 4,mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  exact ⟨size_recovered h₁ h₃ hX (hw.pos hk)
    (h₂.trans (le_self_pow₀ (by linarith) (by decide))) hz hu hb,
    budget_cost h₁ (hM.1.trans hn) hX (hw.pos hk) hz hu hb (hs _ hM.1 _ hX.2.2.1)⟩

end KacChapterSeven
