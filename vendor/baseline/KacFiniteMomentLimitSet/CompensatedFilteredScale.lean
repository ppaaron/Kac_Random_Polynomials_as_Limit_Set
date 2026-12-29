import KacFiniteMomentLimitSet.FiniteFilterScaleNodeLower
import KacFiniteMomentLimitSet.LatticeFilterAmplitudeLoss

set_option autoImplicit false

open Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem admissible_filter_scale_compensated_lower
    {t h a a₁ b ε θ : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8) (hh : 1 ≤ h)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hb : 0 < b) (hε : 0 < ε)
    (hLarge : 3 ≤ ε * h) {q : ℕ} (hqLo : a₁ * h ≤ (q : ℝ))
    (E : Finset ℕ) (hqHi : (q : ℝ) + 4 * (E.card : ℝ) + 3 < b * h)
    (hLoss : (E.card : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h)
    (hθ : (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ θ) :
    let F := kacOriginJetSupport t a b h
    let S := filteredLogDerivativeScale (finiteExponentFilter E) F t q
    0 < S ∧ Real.sqrt (⌊t⁻¹⌋₊ : ℝ) * filterAmplitudeScale E (b * h / t) * kacLogDerivativePeak q ≤
      t ^ q * S * Real.exp (θ * h) := by
  dsimp only
  let ℓ := ⌊t⁻¹⌋₊
  let R := b * h / t
  let H := 4 * (E.card : ℝ) + 3
  let A := filterAmplitudeScale E R
  let C := A * ((ℓ : ℝ) / ((ℓ : ℝ) + 2 * R)) ^ E.card
  let S := filteredLogDerivativeScale (finiteExponentFilter E) (kacOriginJetSupport t a b h) t q
  let L := (A / C) * Real.exp (H ^ 2 / (q : ℝ))
  have hhPos : 0 < h := zero_lt_one.trans_le hh
  have hq : 0 < q := Nat.cast_pos.mp ((mul_pos ha₁ hhPos).trans_le hqLo)
  have hR : 0 < R := div_pos (mul_pos hb hhPos) ht
  have hA : 0 < A := filterAmplitudeScale_pos E hR
  have hStep : 1 / 2 ≤ t * (ℓ : ℝ) := (kacOriginJet_lattice_scales ht htSmall).2.1.1
  have hℓ : 0 < (ℓ : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hStep) ht.le
  have hC : 0 < C := by dsimp only [C]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hPeak := finite_filter_log_scale_peak_lower ht htSmall hhPos hb hq E
    ((mul_le_mul_of_nonneg_right ha hhPos.le).trans hqLo) hqHi
  change Real.sqrt (ℓ : ℝ) * (C * kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ)))) ≤ t ^ q * S at hPeak
  have hLeftPos : 0 < Real.sqrt (ℓ : ℝ) * (C * kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ)))) := by
    have hP := kacLogDerivativePeak_pos q
    positivity
  have hS : 0 < S := pos_of_mul_pos_right (hLeftPos.trans_le hPeak) (pow_nonneg ht.le _)
  have hFilter := (filter_amplitude_ratio_le_power E hR hℓ (lattice_filter_amplitude_ratio ht htSmall hh hb)).trans
    (admissible_power_loss_bound (show 1 ≤ 1 + 4 * b by linarith only [hb]) hh hLoss)
  have hQuad := admissible_filter_cell_quadratic_loss ha₁ hε hh hLarge hqLo hLoss
  have hLossTotal : (Real.log (1 + 4 * b) + 1) * ε * h + H ^ 2 / (q : ℝ) ≤ θ * h := by
    have h := mul_le_mul_of_nonneg_right hθ hhPos.le
    dsimp only [H]
    nlinarith only [h, hQuad]
  have hLBound : L ≤ Real.exp (θ * h) := by
    dsimp only [L]
    calc
      _ ≤ Real.exp ((Real.log (1 + 4 * b) + 1) * ε * h) * Real.exp (H ^ 2 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hFilter (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hLossTotal
  refine ⟨hS, ?_⟩
  calc
    _ = (Real.sqrt (ℓ : ℝ) * (C * kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ))))) * L := by
      change Real.sqrt (ℓ : ℝ) * A * kacLogDerivativePeak q = _
      dsimp only [L]
      rw [Real.exp_neg]
      field_simp [hC.ne', (Real.exp_pos (H ^ 2 / (q : ℝ))).ne']
      <;> ring
    _ ≤ (t ^ q * S) * L := mul_le_mul_of_nonneg_right hPeak hL.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hLBound (by positivity)

end KacFiniteMomentLimitSet
