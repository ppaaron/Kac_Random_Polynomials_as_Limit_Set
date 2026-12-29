import KacFiniteMomentLimitSet.FilterAmplitudeLoss
import KacLimitSet2611.KacOriginJetInverseAsymptotic

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem finite_filter_logJet_inverse_envelope
    {d q₀ : ℕ} (hd : 2 ≤ d) (E F : Finset ℕ)
    {t h η a C_F C_R R step H γ ε C R₀ δ : ℝ}
    (ht : 0 < t) (hh : 1 ≤ h) (hη : 0 < η) (ha : 0 < a)
    (hF₀ : 0 ≤ C_F) (hR₀ : 0 ≤ R) (hStep : 1 / 2 ≤ step) (hH₀ : 0 ≤ H)
    (hD : (d : ℝ) ≤ η * h) (hD₁ : η * h / 2 ≤ ((d - 1 : ℕ) : ℝ))
    (hq : a * h ≤ (q₀ : ℝ)) (hF : (F.card : ℝ) ≤ C_F * h / t)
    (hR : R ≤ C_R * h) (hH : H ≤ 3 * η * h)
    (hBase : 1 ≤ 16 * Real.exp 1 * C_R / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * C_R / η) + 9 * η ^ 2 / a ≤ γ)
    (hC : 1 ≤ C) (hScale : 0 < R₀) (hδ : 0 < δ)
    (hRatio : (δ + 2 * R₀) / δ ≤ C * h)
    (hLoss : (E.card : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h) :
    Real.sqrt (d : ℝ) *
      ((filterAmplitudeScale E R₀ / (filterAmplitudeScale E R₀ * (δ / (δ + 2 * R₀)) ^ E.card)) *
        kacLogJetInverseBound F q₀ d R step H) ≤
      (Real.sqrt (η * C_F) * h / Real.sqrt t) * Real.exp ((γ + (Real.log C + 1) * ε) * h) := by
  have hhPos : 0 < h := zero_lt_one.trans_le hh
  have hUnfiltered := sqrt_dim_mul_logJetInverseBound_le_of_scales hd F ht hhPos hη ha hF₀ hR₀ hStep hH₀
    hD hD₁ hq hF hR hH hBase hExponent
  have hFilter := (filter_amplitude_ratio_le_power E hScale hδ hRatio).trans
    (admissible_power_loss_bound hC hh hLoss)
  have hNonneg : 0 ≤ Real.sqrt (d : ℝ) * kacLogJetInverseBound F q₀ d R step H := by
    unfold kacLogJetInverseBound
    have hStepPos : 0 < step := by linarith only [hStep]
    positivity
  calc
    _ = (filterAmplitudeScale E R₀ / (filterAmplitudeScale E R₀ * (δ / (δ + 2 * R₀)) ^ E.card)) *
        (Real.sqrt (d : ℝ) * kacLogJetInverseBound F q₀ d R step H) := by ring
    _ ≤ Real.exp ((Real.log C + 1) * ε * h) *
        ((Real.sqrt (η * C_F) * h / Real.sqrt t) * Real.exp (γ * h)) :=
      mul_le_mul hFilter hUnfiltered hNonneg (Real.exp_pos _).le
    _ = _ := by
      rw [show (γ + (Real.log C + 1) * ε) * h = γ * h + (Real.log C + 1) * ε * h by ring, Real.exp_add]
      ring

end KacFiniteMomentLimitSet
