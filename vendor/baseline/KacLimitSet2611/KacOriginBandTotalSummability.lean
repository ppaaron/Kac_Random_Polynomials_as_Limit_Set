import KacLimitSet2611.KacOriginBudgetLimits
import KacLimitSet2611.KacOriginTailSummability

/-! The cost of all bounded height assignments is absorbed by the
arbitrary exponential rate for the total count. -/
open Filter Finset
open scoped Topology

namespace KacLimitSet2611

theorem originBand_card_le_last_add_one (r₀ R : ℕ) :
    ((Finset.Ioc r₀ R).card:ℝ)≤(R:ℝ)+1 := by
  have hs : Finset.Ioc r₀ R ⊆ Finset.range (R+1) := fun r hr =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hr).2)
  have hh := Finset.card_le_card hs
  rw [Finset.card_range] at hh
  exact_mod_cast hh

theorem summable_originBand_total_tail_bound {β g δ Λ : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hg : 1 < g) (hδ : 0 < δ) (hΛ : 4≤Λ*δ) (r₀ : ℕ) :
    Summable (fun n : ℕ =>
      let R := originLastBand g (kacMainWindowStart β n)
      let T := originDegreeHeightTarget δ n
      ((T:ℝ)+1)^(Finset.Ioc r₀ R).card*Real.exp (-(Λ*(T:ℝ)))) := by
  have hΛ₀ : 0 < Λ := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h hδ.le
    linarith only [hh,hΛ]
  have hb := tendsto_originBand_log_target_budget hβ hβ₁ hg hδ
  apply (summable_inverse_shifted_nat_square 3).of_norm_bounded_eventually_nat
  filter_upwards [hb.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num)),
    tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop 1)] with n hn hn₁
  dsimp only
  let N := (n:ℝ)+3
  let x := Real.log N
  let R := originLastBand g (kacMainWindowStart β n)
  let T := originDegreeHeightTarget δ n
  let J := (Finset.Ioc r₀ R).card
  have hN : 0 < N := by unfold N; positivity
  have hx : 0 < x := zero_lt_one.trans_le hn₁
  have hT : δ*x≤(T:ℝ) := Nat.le_ceil _
  have hJ : (J:ℝ)≤(R:ℝ)+1 := originBand_card_le_last_add_one r₀ R
  have hlog : 0≤Real.log ((T:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hcost : (J:ℝ)*Real.log ((T:ℝ)+1)≤x := by
    refine (mul_le_mul_of_nonneg_right hJ hlog).trans ?_
    simpa only [one_mul] using (div_le_iff₀ hx).mp hn
  have hcost' : 4*x≤Λ*(T:ℝ) := by
    calc
      _ ≤ (Λ*δ)*x := mul_le_mul_of_nonneg_right hΛ hx.le
      _ = Λ*(δ*x) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hΛ₀.le
  change ‖((T:ℝ)+1)^J*Real.exp (-(Λ*(T:ℝ)))‖≤(N^2)⁻¹
  rw [Real.norm_of_nonneg (by positivity)]
  have hP : 0<(T:ℝ)+1 := by positivity
  rw [←Real.exp_log hP,←Real.exp_nat_mul,←Real.exp_add,
    ←Real.exp_log hN,←Real.exp_nat_mul,←Real.exp_neg]
  apply Real.exp_le_exp.mpr
  change (J:ℝ)*Real.log ((T:ℝ)+1)-(Λ*(T:ℝ))≤ -(2*x)
  linarith only [hcost,hcost',hx]

theorem eventually_originBand_count_threshold_le_log {β g δ K H : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hg : 1 < g) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (r₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let R := originLastBand g (kacMainWindowStart β n)
      let T := originDegreeHeightTarget δ n
      let S := Finset.Ioc r₀ R
      let F := originDegreeHeightFloor K H n
      ((T+S.card*F:ℕ):ℝ)≤(4*δ)*Real.log (n:ℝ) := by
  have hlim := tendsto_originBand_heightFloor_budget hβ hβ₁ hg hK hH
  filter_upwards [hlim.eventually (eventually_le_nhds (show 0 < δ/2 by positivity)),
    tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop (2/δ)),
    eventually_ge_atTop (3:ℕ)] with n hn hL hn₃
  dsimp only
  let N := (n:ℝ)+3
  let x := Real.log N
  let R := originLastBand g (kacMainWindowStart β n)
  let T := originDegreeHeightTarget δ n
  let F := originDegreeHeightFloor K H n
  let J := (Finset.Ioc r₀ R).card
  have hx : 0 < x := (by positivity : 0 < 2/δ).trans_le hL
  have hh : 1≤(δ/2)*x := by
    have h := (div_le_iff₀ hδ).mp hL
    nlinarith only [h]
  have hT : (T:ℝ)≤δ*x+1 := (Nat.ceil_lt_add_one (mul_nonneg hδ.le hx.le)).le
  have hJ : (J:ℝ)*(F:ℝ)≤(δ/2)*x := by
    refine (mul_le_mul_of_nonneg_right (originBand_card_le_last_add_one r₀ R) (Nat.cast_nonneg F)).trans ?_
    exact (div_le_iff₀ hx).mp hn
  have hn₃' : (3:ℝ)≤n := by exact_mod_cast hn₃
  have hN : N≤(n:ℝ)^2 := by
    unfold N
    nlinarith only [hn₃',mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hn₃')]
  have hlog : x≤2*Real.log (n:ℝ) := by
    have h := Real.log_le_log (show 0 < N by unfold N; positivity) hN
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  change ((T+J*F:ℕ):ℝ)≤(4*δ)*Real.log (n:ℝ)
  push_cast
  have h := mul_le_mul_of_nonneg_left hlog (show 0≤2*δ by positivity)
  nlinarith only [hT,hJ,hh,h]

end KacLimitSet2611

