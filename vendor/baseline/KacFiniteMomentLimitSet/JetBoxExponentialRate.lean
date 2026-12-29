import KacLimitSet2611.KacOriginJetRate

set_option autoImplicit false

open Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem exists_jet_box_numeric_exponential_rate {C η b γ r L : ℝ}
    (hC : 0 < C) (hη : 0 < η) (hγ : 0 < γ) (hr : 0 < r) (hL : 0 < L) :
    ∃ T > 0, ∃ H ≥ 1, ∀ t h : ℝ, 0 < t → t ≤ T → H ≤ h →
      Real.exp (1 / 2) *
        (C * (Real.sqrt t + ((Real.sqrt (η * h) * Real.sqrt (η * (b + 1))) * h *
          Real.exp (-γ * h / 2)) / r)) ^ ⌊η * h⌋₊ ≤ Real.exp (-(L * h)) := by
  let K := 2 * (L + 1) / η
  have hK : 0 < K := by dsimp only [K]; positivity
  let e := Real.exp (-K) / (2 * C)
  have he : 0 < e := by dsimp only [e]; positivity
  let T := min (1 / 8) (e ^ 2)
  have hT : 0 < T := lt_min (by norm_num) (sq_pos_of_pos he)
  have hevent := (tendsto_originJetRateCorrection (η := η) (C := b + 1) (r := r) hγ).eventually
    (eventually_lt_nhds he)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevent
  let H := max M (max 1 (4 / η))
  have hH : 1 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨T, hT, H, hH, ?_⟩
  intro t h ht htT hHh
  have hh : 1 ≤ h := hH.trans hHh
  have hhη : 4 ≤ η * h := by
    have hs : 4 / η ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans hHh)
    have h' := (div_le_iff₀ hη).mp hs
    simpa only [mul_comm] using h'
  have htS : Real.sqrt t ≤ e := by
    have hs := Real.sqrt_le_sqrt (htT.trans (min_le_right _ _))
    simpa only [Real.sqrt_sq he.le] using hs
  have hHsmall := (hM h ((le_max_left _ _).trans hHh)).le
  let w := ((Real.sqrt (η * h) * Real.sqrt (η * (b + 1))) * h * Real.exp (-γ * h / 2)) / r
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hBase : C * (Real.sqrt t + w) ≤ Real.exp (-K) := by
    calc
      _ ≤ C * (e + e) := mul_le_mul_of_nonneg_left (add_le_add htS hHsmall) hC.le
      _ = _ := by dsimp only [e]; field_simp [hC.ne']; ring
  let d := ⌊η * h⌋₊
  have hd : η * h / 2 ≤ (d : ℝ) := by
    have hF := Nat.lt_floor_add_one (η * h)
    change η * h < (d : ℝ) + 1 at hF
    linarith only [hF, hhη]
  have hF : K * (η * h / 2) = (L + 1) * h := by dsimp only [K]; field_simp [hη.ne']
  have hineq : (L + 1) * h ≤ K * (d : ℝ) := hF ▸ mul_le_mul_of_nonneg_left hd hK.le
  change Real.exp (1 / 2) * (C * (Real.sqrt t + w)) ^ d ≤ _
  calc
    _ ≤ Real.exp (1 / 2) * (Real.exp (-K)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase d) (Real.exp_pos _).le
    _ = Real.exp (1 / 2 - (d : ℝ) * K) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hh, hineq])

end KacFiniteMomentLimitSet
