import KacFiniteMomentLimitSet.InitialAnnulusBudgets

set_option autoImplicit false

open Filter Finset
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def rightTransitionLowerIndex (T : ℝ) : ℕ := ⌊(T - 4 * Real.log T) / Real.log 2⌋₊
noncomputable def rightTransitionUpperIndex (T : ℝ) : ℕ := ⌈(T - 2 * Real.log T + Real.log 2) / Real.log 2⌉₊
noncomputable def rightTransitionRows (T : ℝ) : Finset (Bool × ℕ) :=
  (Finset.univ : Finset Bool) ×ˢ Finset.Icc (rightTransitionLowerIndex T) (rightTransitionUpperIndex T)

theorem eventually_log_le_eighth_linear :
    ∀ᶠ T : ℝ in atTop, Real.log T ≤ T / 8 := by
  have hLimit : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLimit.eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with T hT hRatio
  have h := (div_le_iff₀ hT).mp hRatio
  nlinarith only [h]

theorem rightTransitionLowerIndex_tendsto :
    Tendsto rightTransitionLowerIndex atTop atTop := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTop : Tendsto (fun T : ℝ => (T - 4 * Real.log T) / Real.log 2) atTop atTop := by
    have hBound : ∀ᶠ T : ℝ in atTop,
        T / (2 * Real.log 2) ≤ (T - 4 * Real.log T) / Real.log 2 := by
      filter_upwards [eventually_log_le_eighth_linear] with T hT
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2) hLog).mpr
      nlinarith only [hT, hLog]
    exact tendsto_atTop_mono' atTop hBound (tendsto_id.atTop_div_const (by positivity))
  exact tendsto_nat_floor_atTop.comp hTop

theorem rightTransitionRows_index_bounds {T : ℝ} {s : Bool × ℕ}
    (hs : s ∈ rightTransitionRows T) :
    rightTransitionLowerIndex T ≤ s.2 ∧ s.2 ≤ rightTransitionUpperIndex T :=
  Finset.mem_Icc.mp (Finset.mem_product.mp hs).2

theorem eventually_rightTransitionRows_card_bound :
    ∀ᶠ T : ℝ in atTop, ((rightTransitionRows T).card : ℝ) ≤
      (4 / Real.log 2) * Real.log T + 8 := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_log_le_eighth_linear] with T hT hLogT
  let a := (T - 4 * Real.log T) / Real.log 2
  let b := (T - 2 * Real.log T + Real.log 2) / Real.log 2
  have hNonneg : 0 ≤ a := by dsimp only [a]; apply div_nonneg _ hLog.le; linarith only [hT, hLogT]
  have hab : a ≤ b := by
    dsimp only [a, b]
    apply div_le_div_of_nonneg_right _ hLog.le
    linarith only [Real.log_nonneg hT, hLog]
  have hLo : (rightTransitionLowerIndex T : ℝ) ≤ a := Nat.floor_le hNonneg
  have hHi : b ≤ (rightTransitionUpperIndex T : ℝ) := Nat.le_ceil b
  have hOrder : rightTransitionLowerIndex T ≤ rightTransitionUpperIndex T := by
    exact_mod_cast hLo.trans (hab.trans hHi)
  have hFloor := Nat.lt_floor_add_one a
  have hCeil := Nat.ceil_lt_add_one (hNonneg.trans hab)
  have hCard : ((rightTransitionRows T).card : ℝ) =
      2 * ((rightTransitionUpperIndex T : ℝ) + 1 - (rightTransitionLowerIndex T : ℝ)) := by
    rw [rightTransitionRows, Finset.card_product, Nat.card_Icc]
    norm_num only [Finset.card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    rw [Nat.cast_sub (Nat.le_succ_of_le hOrder), Nat.cast_succ]
  rw [hCard]
  change a < (rightTransitionLowerIndex T : ℝ) + 1 at hFloor
  change (rightTransitionUpperIndex T : ℝ) < b + 1 at hCeil
  have hDiff : b - a = (2 / Real.log 2) * Real.log T + 1 := by
    dsimp only [a, b]
    field_simp
    <;> ring
  have hDiff' : 2 * (b - a) = (4 / Real.log 2) * Real.log T + 2 := by
    rw [hDiff]
    ring
  linarith only [hFloor, hCeil, hDiff']

theorem rightTransitionRows_baseline_sublinear :
    Tendsto (fun T : ℝ => ((rightTransitionRows T).card : ℝ) *
      (initialWindowJetBaseline T : ℝ) / T) atTop (𝓝 0) := by
  have hLimit : Tendsto (fun T : ℝ =>
      2 * (((4 / Real.log 2) * Real.log T + 8) / T ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have hLog := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).const_mul (4 / Real.log 2)
    have hConst : Tendsto (fun T : ℝ => (8 : ℝ) / T ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    simpa only [add_div, mul_div_assoc, mul_zero, zero_add] using (hLog.add hConst).const_mul 2
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ ((rightTransitionRows T).card : ℝ) *
      (initialWindowJetBaseline T : ℝ) / T ∧
      ((rightTransitionRows T).card : ℝ) * (initialWindowJetBaseline T : ℝ) / T ≤
        2 * (((4 / Real.log 2) * Real.log T + 8) / T ^ (1 / 4 : ℝ)) := by
    filter_upwards [eventually_rightTransitionRows_card_bound, eventually_ge_atTop (1 : ℝ)] with T hCard hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hCeil := Nat.ceil_lt_add_one (Real.rpow_nonneg hTpos.le (3 / 4 : ℝ))
    have hOne := Real.one_le_rpow hT (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hBase : (initialWindowJetBaseline T : ℝ) ≤ 2 * T ^ (3 / 4 : ℝ) := by
      dsimp only [initialWindowJetBaseline]
      linarith only [hCeil, hOne]
    have hNum := mul_le_mul hCard hBase (by positivity : 0 ≤ (initialWindowJetBaseline T : ℝ))
      ((Nat.cast_nonneg (rightTransitionRows T).card).trans hCard)
    refine ⟨by positivity, (div_le_div_of_nonneg_right hNum hTpos.le).trans_eq ?_⟩
    have hPow : T = T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    conv_lhs => arg 2; rw [hPow]
    field_simp
    <;> ring
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hLimit

theorem eventually_rightTransitionRows_scale {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∀ᶠ T : ℝ in atTop, ∀ s ∈ rightTransitionRows T, 2 / (2 : ℝ) ^ s.2 ≤ t₀ := by
  obtain ⟨u₀, hu₀⟩ := exists_initial_annulus_scale ht₀
  filter_upwards [rightTransitionLowerIndex_tendsto.eventually (eventually_ge_atTop u₀)] with T hT
  intro s hs
  exact hu₀ s.2 (hT.trans (rightTransitionRows_index_bounds hs).1)

end KacFiniteMomentLimitSet
