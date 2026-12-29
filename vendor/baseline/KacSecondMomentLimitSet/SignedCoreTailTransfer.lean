import KacSecondMomentLimitSet.GaussianSignedCoreCounts
import KacFiniteMomentLimitSet.CommonPathCouplings
import KacLimitSet2611.MeasurableKacRootCounts
import KacLimitSet2611.ExponentialCoefficientLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

noncomputable def signedPolynomialWindowCount (ξ : ℕ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (realRootCount (kacPolynomial (signedKacCoefficients 1 ξ) n) (Icc (Real.tanh a) (Real.tanh b)) : ℝ) +
    (realRootCount (kacPolynomial (signedKacCoefficients (-1) ξ) n) (Icc (Real.tanh a) (Real.tanh b)) : ℝ)

theorem measurable_signedPolynomialWindowCount (n : ℕ) (a b : ℝ) :
    Measurable (fun ξ => signedPolynomialWindowCount ξ n a b) := by
  have hCount (σ : ℝ) : Measurable (fun ξ : ℕ → ℝ =>
      (realRootCount (kacPolynomial (signedKacCoefficients σ ξ) n) (Icc (Real.tanh a) (Real.tanh b)) : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun j : ℕ => (j : ℝ))).comp
      ((measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc).comp
        (measurable_pi_lambda _ (fun j => measurable_const.mul (measurable_pi_apply j))))
  exact (hCount 1).add (hCount (-1))

theorem signed_core_comparison_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (X G : Ω → ℕ → ℝ)
    (hX : MeasurePreserving X P (iidCoefficientMeasure ν))
    (hG : MeasurePreserving G P gaussianCoefficientMeasure)
    (n : ℕ) {a b R e s t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R)
    (hThreshold : t + 2 * e ≤ s) (Epos Eneg : Set Ω)
    (hPos : ∀ sample ∉ Epos,
      (realRootCount (kacPolynomial (signedKacCoefficients 1 (X sample)) n) (Icc (Real.tanh a) (Real.tanh b)) : ℝ) ≤
        gaussianIntervalZeroCount a b (signedKacCoefficients 1 (G sample)) + e)
    (hNeg : ∀ sample ∉ Eneg,
      (realRootCount (kacPolynomial (signedKacCoefficients (-1) (X sample)) n) (Icc (Real.tanh a) (Real.tanh b)) : ℝ) ≤
        gaussianIntervalZeroCount a b (signedKacCoefficients (-1) (G sample)) + e) :
    (iidCoefficientMeasure ν).real {ξ | s ≤ signedPolynomialWindowCount ξ n a b} ≤
      P.real Epos + P.real Eneg +
        gaussianCoefficientMeasure.real {g | t ≤ (gaussianIntervalZeroCount (-R) R g : ℝ)} := by
  let Bad := {ξ : ℕ → ℝ | s ≤ signedPolynomialWindowCount ξ n a b}
  let F := {g : ℕ → ℝ | t ≤ (gaussianIntervalZeroCount (-R) R g : ℝ)}
  have hBad : MeasurableSet Bad := measurableSet_le measurable_const (measurable_signedPolynomialWindowCount n a b)
  have hSub : ∀ᵐ sample ∂P, sample ∈ X ⁻¹' Bad → sample ∈ (Epos ∪ Eneg) ∪ G ⁻¹' F := by
    filter_upwards [hG.quasiMeasurePreserving.ae gaussian_signed_window_counts_le_full_ae] with sample hFull
    intro hRaw
    by_cases hpos : sample ∈ Epos
    · exact Or.inl (Or.inl hpos)
    by_cases hneg : sample ∈ Eneg
    · exact Or.inl (Or.inr hneg)
    right
    have hRaw' : s ≤ signedPolynomialWindowCount (X sample) n a b := hRaw
    have hPos' := hPos sample hpos
    have hNeg' := hNeg sample hneg
    have hFullReal : (gaussianIntervalZeroCount a b (signedKacCoefficients 1 (G sample)) : ℝ) +
        gaussianIntervalZeroCount a b (signedKacCoefficients (-1) (G sample)) ≤
          gaussianIntervalZeroCount (-R) R (G sample) := by exact_mod_cast hFull a b R ha hab hbR
    change t ≤ (gaussianIntervalZeroCount (-R) R (G sample) : ℝ)
    dsimp only [signedPolynomialWindowCount] at hRaw'
    linarith only [hRaw', hPos', hNeg', hFullReal, hThreshold]
  rw [← hX.measureReal_preimage hBad.nullMeasurableSet]
  have hMono : P.real (X ⁻¹' Bad) ≤ P.real ((Epos ∪ Eneg) ∪ G ⁻¹' F) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
  exact hMono.trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _) (measureReal_preimage_le_of_preserving hG F)).trans_eq (by ring)))

end KacSecondMomentLimitSet
