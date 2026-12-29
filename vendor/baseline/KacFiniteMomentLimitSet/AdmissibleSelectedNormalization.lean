import KacFiniteMomentLimitSet.FilteredSelectedOrderGeometry
import KacFiniteMomentLimitSet.CompensatedFilteredScale

set_option autoImplicit false

open KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem admissible_selected_derivative_normalization
    {t a a₁ b η ε : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hη : 0 < η) (hε : 0 < ε)
    (hεη : ε ≤ η / 16) (hGap : 8 * η ≤ b - a₁) (hSmall : a₁ + η ≤ 1 / 4)
    (hKernelLoss : (Real.log (1 + 4 * b) + 1) * ε + 25 * ε ^ 2 / a₁ ≤ 1 / 8)
    {h : ℕ} (hh : 8 ≤ h) (hDim : 8 ≤ η * (h : ℝ)) (hLarge : 3 ≤ ε * (h : ℝ))
    (E : Finset ℕ) (hLoss : (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) ≤ ε * (h : ℝ))
    (j : Fin ⌊η * (h : ℝ)⌋₊) :
    let q := ⌈a₁ * (h : ℝ)⌉₊ + j.val
    let F := kacOriginJetSupport t a b (h : ℝ)
    let R := b * (h : ℝ) / t
    let ℓ := (⌊t⁻¹⌋₊ : ℝ)
    0 < R ∧ 0 < ℓ ∧ 1 / 2 ≤ t * ℓ ∧ 0 < q ∧ 2 * q ≤ h ∧
      0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q ∧
      (E.card : ℝ) / R ≤ t / 8 ∧
      Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
        t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp ((h : ℝ) / 8) := by
  dsimp only
  let R := b * (h : ℝ) / t
  let ℓ := (⌊t⁻¹⌋₊ : ℝ)
  have hhReal : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hhPos : 0 < (h : ℝ) := zero_lt_one.trans_le hhReal
  have hb : 0 < b := by linarith only [ha₁, hη, hGap]
  have hR : 0 < R := div_pos (mul_pos hb hhPos) ht
  obtain ⟨hq, hqLo, hqh, hqRoom⟩ := filtered_selected_order_geometry ha₁ hη hεη hGap hSmall hh hDim E hLoss j
  obtain ⟨hS, hScale⟩ := admissible_filter_scale_compensated_lower ht htSmall hhReal
    ha₁ ha hb hε hLarge hqLo E hqRoom hLoss hKernelLoss
  have hStep : 1 / 2 ≤ t * ℓ := (kacOriginJet_lattice_scales ht htSmall).2.1.1
  have hℓ : 0 < ℓ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hStep) ht.le
  have hLog : 1 ≤ Real.log (Real.exp 1 + (h : ℝ)) := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp (1 : ℝ)).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith only [hhPos])
  have hKLog : (E.card : ℝ) ≤ (E.card : ℝ) * Real.log (Real.exp 1 + (h : ℝ)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg E.card)
  have hεb : ε ≤ b / 8 := by linarith only [hεη, hGap, ha₁, hη]
  have hK : (E.card : ℝ) ≤ (b / 8) * (h : ℝ) :=
    (hKLog.trans hLoss).trans (mul_le_mul_of_nonneg_right hεb hhPos.le)
  have hSlope : (E.card : ℝ) / R ≤ t / 8 := by
    apply (div_le_iff₀ hR).mpr
    calc
      _ ≤ (b / 8) * (h : ℝ) := hK
      _ = _ := by dsimp only [R]; field_simp <;> ring
  refine ⟨hR, hℓ, hStep, hq, hqh, hS, hSlope, ?_⟩
  simpa only [one_div_mul_eq_div] using hScale

end KacFiniteMomentLimitSet
