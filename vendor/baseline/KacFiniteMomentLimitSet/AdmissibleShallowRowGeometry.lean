import KacFiniteMomentLimitSet.AdmissibleSelectedNormalization

set_option autoImplicit false

open Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem admissible_shallow_row_geometry
    {t η ε : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 16)
    (hGap : 8 * η ≤ (1 / 4 : ℝ) - 1 / 8) (hSmall : (1 / 8 : ℝ) + η ≤ 1 / 4)
    (hKernelLoss : (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε + 25 * ε ^ 2 / (1 / 8 : ℝ) ≤ 1 / 8)
    {h : ℕ} (hh : 8 ≤ h) (hDim : 8 ≤ η * (h : ℝ)) (hLarge : 3 ≤ ε * (h : ℝ))
    (E : Finset ℕ) (hLoss : (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ)) :
    let d := ⌊η * (h : ℝ)⌋₊
    let R := (1 / 4 : ℝ) * (h : ℝ) / t
    let ℓ := (⌊t⁻¹⌋₊ : ℝ)
    let F := kacOriginJetSupport t (1 / 32) (1 / 4) (h : ℝ)
    0 < d ∧ d ≤ h ∧ E.card ≤ h ∧ 0 < R ∧ 0 < ℓ ∧ 1 / 2 ≤ t * ℓ ∧
      (E.card : ℝ) / R ≤ t / 8 ∧
      ∀ j : Fin d, let q := ⌈(1 / 8 : ℝ) * (h : ℝ)⌉₊ + j.val
        0 < q ∧ 2 * q ≤ h ∧ 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q ∧
        Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
          t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp ((h : ℝ) / 8) := by
  dsimp only
  have hhReal : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hhPos : 0 < (h : ℝ) := zero_lt_one.trans_le hhReal
  have hDimOne : ((1 : ℕ) : ℝ) ≤ η * (h : ℝ) := by
    norm_num only [Nat.cast_one]
    linarith only [hDim]
  have hDimPos : 0 < ⌊η * (h : ℝ)⌋₊ := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor hDimOne)
  have hηOne : η ≤ 1 := by linarith only [hSmall]
  have hDimBound : ⌊η * (h : ℝ)⌋₊ ≤ h := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (mul_nonneg hη.le hhPos.le)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hηOne hhPos.le)
  have hLog : 1 ≤ Real.log (Real.exp 1 + (h : ℝ)) := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp (1 : ℝ)).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith only [hhPos])
  have hCard : E.card ≤ h := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hK : (E.card : ℝ) ≤ (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg E.card)
    have hεOne : ε ≤ 1 := by linarith only [hεη, hηOne]
    exact (hK.trans hLoss).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hεOne hhPos.le)
  have hNorm (j : Fin ⌊η * (h : ℝ)⌋₊) := admissible_selected_derivative_normalization
    (a := 1 / 32) (a₁ := 1 / 8) (b := 1 / 4) ht htSmall (by norm_num) (by norm_num)
    hη hε hεη hGap hSmall hKernelLoss hh hDim hLarge E hLoss j
  obtain ⟨hR, hℓ, hStep, _, _, _, hSlope, _⟩ := hNorm ⟨0, hDimPos⟩
  refine ⟨hDimPos, hDimBound, hCard, hR, hℓ, hStep, hSlope, ?_⟩
  intro j
  obtain ⟨_, _, _, hq, hqh, hS, _, hPeak⟩ := hNorm j
  exact ⟨hq, hqh, hS, hPeak⟩

end KacFiniteMomentLimitSet
