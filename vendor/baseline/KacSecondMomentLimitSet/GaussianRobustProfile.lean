import KacSecondMomentLimitSet.GaussianRobustCountBand
import KacSecondMomentLimitSet.GaussianPersistenceLower
import KacSecondMomentLimitSet.ExponentialRateGap

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

def GaussianRobustProfile (a L c τ κ c₀ ρ : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a (a+L) ρ) →
    (∀ z ∈ closedRealTube a (a+L) ρ, ‖H z‖ ≤ Real.exp (-c₀*L^κ)) →
    (∀ u ∈ Icc a (a+L), (H (u : ℂ)).im = 0) →
    {u | u ∈ Icc a (a+L) ∧ gaussianRegularProcess u g + (H (u : ℂ)).re = 0}.Finite ∧
    (c-τ)*L ≤ ({u | u ∈ Icc a (a+L) ∧ gaussianRegularProcess u g + (H (u : ℂ)).re = 0}.ncard : ℝ) ∧
    ({u | u ∈ Icc a (a+L) ∧ gaussianRegularProcess u g + (H (u : ℂ)).re = 0}.ncard : ℝ) ≤ (c+τ)*L

theorem gaussian_robust_high_profile_probability
    {c s τ κ c₀ ρ : ℝ} (hs : 0 < s) (hTilt : deriv kacPressure s = c)
    (hJ : 0 < c*s-kacPressure s) (hJ₁ : c*s-kacPressure s < 1)
    (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ a : ℝ, 2 ≤ a →
      ∃ A : Set (ℕ → ℝ), MeasurableSet A ∧ Real.exp (-r*L) ≤ gaussianCoefficientMeasure.real A ∧
        ∀ g ∈ A, GaussianRobustProfile a L c τ κ c₀ ρ g := by
  let J : ℝ := c*s-kacPressure s
  let η : ℝ := min (τ/2) ((1-J)/(8*s))
  let δ : ℝ := (1-J)/8
  have hGap : 0 < 1-J := sub_pos.mpr hJ₁
  have hη : 0 < η := lt_min (half_pos hτ) (div_pos hGap (by positivity))
  have hδ : 0 < δ := div_pos hGap (by norm_num)
  have hητ : η ≤ τ/2 := min_le_left _ _
  have hSη : s*η ≤ (1-J)/8 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 8*s)).mp (min_le_right (τ/2) ((1-J)/(8*s)))
    change η*(8*s) ≤ 1-J at h
    nlinarith
  let v : ℝ := J+s*η+δ
  have hv : 0 < v := by dsimp only [v]; exact add_pos (add_pos hJ (mul_pos hs hη)) hδ
  have hv₁ : v < 1 := by dsimp only [v,δ]; linarith
  let r : ℝ := (v+1)/2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hr₁ : r < 1 := by dsimp only [r]; linarith
  have hvr : v < r := by dsimp only [r]; linarith
  refine ⟨r,hr,hr₁,?_⟩
  have hRate := eventually_exp_rate_gap_sub (b := 0) (K := 5) hvr (by linarith : r < 2)
  filter_upwards [eventually_gaussian_count_band_probability_lower hs hTilt hη hδ,
    gaussian_robust_count_band hκ hκ₁ (half_pos hτ) hc₀ hρ 2, hRate, eventually_gt_atTop (0 : ℝ)]
    with L hBand hRobust hRate hL
  intro a ha
  obtain ⟨A,hA,hProb,hGood⟩ := hRobust a (a+L) (c-η) (c+η) ha (by linarith) (by linarith)
  refine ⟨A,hA,?_,?_⟩
  · have hLower := hBand a
    change Real.exp (-v*L-0) - 5*Real.exp (-2*L) ≥ Real.exp (-r*L) at hRate
    rw [sub_zero] at hRate
    change Real.exp (-v*L) ≤ _ at hLower
    linarith
  · intro g hg H hH hBound hReal
    obtain ⟨hFinite,hLo,hHi⟩ := hGood g hg H hH hBound hReal
    refine ⟨hFinite,?_,?_⟩
    · have h := mul_le_mul_of_nonneg_right hητ hL.le
      nlinarith only [hLo,h]
    · have h := mul_le_mul_of_nonneg_right hητ hL.le
      nlinarith only [hHi,h]

theorem gaussian_robust_zero_profile_probability
    {τ κ c₀ ρ : ℝ} (hτ : 0 < τ) (hκ : 3/4 < κ) (hκ₁ : κ < 1) (hc₀ : 0 < c₀) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ a : ℝ, 2 ≤ a →
      ∃ A : Set (ℕ → ℝ), MeasurableSet A ∧ Real.exp (-r*L) ≤ gaussianCoefficientMeasure.real A ∧
        ∀ g ∈ A, GaussianRobustProfile a L 0 τ κ c₀ ρ g := by
  let v : ℝ := Real.log 6 / 2
  have hv : 0 < v := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hv₁ : v < 1 := gaussian_persistence_rate_lt_one
  let r : ℝ := (v+1)/2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hr₁ : r < 1 := by dsimp only [r]; linarith
  have hvr : v < r := by dsimp only [r]; linarith
  refine ⟨r,hr,hr₁,?_⟩
  have hRate := eventually_exp_rate_gap_sub (b := Real.log 6) (K := 5) hvr (by linarith : r < 2)
  filter_upwards [gaussian_robust_count_band hκ hκ₁ hτ hc₀ hρ 2, hRate, eventually_gt_atTop (0 : ℝ)]
    with L hRobust hRate hL
  intro a ha
  obtain ⟨A,hA,hProb,hGood⟩ := hRobust a (a+L) 0 0 ha (by linarith) (by linarith)
  have hPersist : Real.exp (-v*L-Real.log 6) ≤ gaussianCoefficientMeasure.real (gaussianCountBand a (a+L) 0 0 L) := by
    have hZero : gaussianPositiveInterval a (a+L) ⊆ gaussianCountBand a (a+L) 0 0 L :=
      gaussian_positive_interval_subset_count_band (by simp : 0 ≤ (0 : ℝ)*L) a
    have hTranslate := gaussian_positive_interval_translate_probability hL a
    rw [zero_add,add_comm L a] at hTranslate
    have h := (gaussian_persistence_exponential_lower hL).trans
      ((le_of_eq hTranslate.symm).trans (measureReal_mono hZero))
    convert h using 1
    congr 1
    dsimp only [v]
    ring
  refine ⟨A,hA,by linarith,?_⟩
  intro g hg
  simpa only [GaussianRobustProfile,zero_sub,zero_add] using hGood g hg

end KacSecondMomentLimitSet
