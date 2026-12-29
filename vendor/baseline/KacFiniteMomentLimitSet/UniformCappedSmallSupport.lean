import KacFiniteMomentLimitSet.CappedCoefficientNonconcentration
import KacLimitSet2611.KacSmallNonzeroMass
import KacLimitSet2611.NonzeroCoefficients

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611
open scoped ENNReal

namespace KacFiniteMomentLimitSet

theorem exists_small_nonzero_mass_real_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν ({0}ᶜ : Set ℝ) ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    ∃ b > 0, ν.real {x : ℝ | x ≠ 0 ∧ |x| < b} ≤ a := by
  obtain ⟨b, hb, hRatio⟩ := exists_small_nonzero_mass_ratio_le ν hν (ENNReal.ofReal_pos.mpr ha)
  have hBound : ν {x : ℝ | x ≠ 0 ∧ |x| < b} ≤ ENNReal.ofReal a := by
    calc
      _ = (ν {x : ℝ | x ≠ 0 ∧ |x| < b} / ν ({0}ᶜ : Set ℝ)) * ν ({0}ᶜ : Set ℝ) :=
        (ENNReal.div_mul_cancel hν (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal a * ν ({0}ᶜ : Set ℝ) := mul_le_mul_left hRatio _
      _ ≤ _ := mul_le_of_le_one_right' prob_le_one
  refine ⟨b, hb, ?_⟩
  simpa only [measureReal_def, ENNReal.toReal_ofReal ha.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound

theorem capped_small_nonzero_relative
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {B b q η : ℝ}
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hq : 0 ≤ q) (hη : 0 ≤ η)
    (hNonzero : η ≤ (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0})
    (hSmall : ν.real {x : ℝ | x ≠ 0 ∧ |x| < b} ≤ q * η / 2) :
    (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0 ∧ |x| < b} ≤
      q * (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0} := by
  have hPos : 0 < ν.real (truncationSet B) := by linarith only [hMass]
  have hFirst : (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0 ∧ |x| < b} ≤ q * η := by
    rw [smallCoefficientLaw_real_apply, ← div_eq_inv_mul]
    apply (div_le_iff₀ hPos).mpr
    have hNum := measureReal_mono (μ := ν)
      (inter_subset_right : truncationSet B ∩ {x : ℝ | x ≠ 0 ∧ |x| < b} ⊆ {x | x ≠ 0 ∧ |x| < b})
    have hProd := mul_le_mul_of_nonneg_left hMass (mul_nonneg hq hη)
    nlinarith only [hNum, hSmall, hProd]
  exact hFirst.trans (mul_le_mul_of_nonneg_left hNonzero hq)

set_option maxHeartbeats 2000000 in
theorem uniform_capped_anchor_and_small_support
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ L r η : ℝ, 1 ≤ L ∧ 0 < r ∧ 0 < η ∧ η < 1 ∧
      (∀ B ≥ L, 1 / 2 ≤ ν.real (truncationSet B) ∧
        IsProbabilityMeasure (smallCoefficientLaw ν B) ∧
        η ≤ (smallCoefficientLaw ν B).real {x : ℝ | r ≤ |x|}) ∧
      ∀ q > 0, ∃ b > 0, b ≤ r ∧ ∀ B ≥ L,
        (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0 ∧ |x| < b} ≤
          q * (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0} := by
  obtain ⟨L, r, η, hL, hr, hη, hηOne, hData⟩ := exists_uniform_capped_interval_nonconcentration hp hM hMean hSecond
  have hAt (B : ℝ) (hB : L ≤ B) : 1 / 2 ≤ ν.real (truncationSet B) ∧
      IsProbabilityMeasure (smallCoefficientLaw ν B) ∧ η ≤ (smallCoefficientLaw ν B).real {x : ℝ | r ≤ |x|} := by
    have hMass := (hData B hB).1
    have hMassPos : 0 < ν.real (truncationSet B) := by linarith only [hMass]
    have hProb := smallCoefficientLaw_probability (ν := ν)
      (B := B) (by intro h; rw [measureReal_def, h, ENNReal.toReal_zero] at hMassPos; linarith only [hMassPos])
    letI := hProb
    refine ⟨hMass, hProb, ?_⟩
    have hGap := (hData B hB).2 0
    simp only [zero_sub, zero_add] at hGap
    have hSum := probReal_add_probReal_compl (μ := smallCoefficientLaw ν B) (s := Icc (-r) r) measurableSet_Icc
    have hSub : (Icc (-r) r)ᶜ ⊆ {x : ℝ | r ≤ |x|} := by
      intro x hx
      by_contra h
      have hAbs : |x| ≤ r := (lt_of_not_ge h).le
      exact hx (abs_le.mp hAbs)
    have hMono := measureReal_mono (μ := smallCoefficientLaw ν B) hSub
    linarith only [hGap, hSum, hMono]
  refine ⟨L, r, η, hL, hr, hη, hηOne, hAt, ?_⟩
  intro q hq
  have hν : ν ({0}ᶜ : Set ℝ) ≠ 0 := measure_nonzero_ne_zero_of_integral_sq_eq_one hSecond
  obtain ⟨b₀, hb₀, hSmall⟩ := exists_small_nonzero_mass_real_le ν hν (show 0 < q * η / 2 by positivity)
  refine ⟨min b₀ r, lt_min hb₀ hr, min_le_right _ _, ?_⟩
  intro B hB
  letI : IsProbabilityMeasure (smallCoefficientLaw ν B) := (hAt B hB).2.1
  have hNonzero : η ≤ (smallCoefficientLaw ν B).real {x : ℝ | x ≠ 0} :=
    (hAt B hB).2.2.trans (measureReal_mono (fun x hx =>
      abs_pos.mp (hr.trans_le hx)))
  apply capped_small_nonzero_relative (hAt B hB).1 hq.le hη.le hNonzero
  exact (measureReal_mono (μ := ν) (show {x : ℝ | x ≠ 0 ∧ |x| < min b₀ r} ⊆
    {x : ℝ | x ≠ 0 ∧ |x| < b₀} from fun x hx =>
      ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)).trans hSmall

end KacFiniteMomentLimitSet
