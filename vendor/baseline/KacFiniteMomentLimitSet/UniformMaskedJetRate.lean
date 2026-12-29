import KacFiniteMomentLimitSet.UniformFilteredJetRate
import KacFiniteMomentLimitSet.UnitPhaseNonconcentration
import KacFiniteMomentLimitSet.MaskedPhaseLinearJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem uniform_admissible_filtered_masked_phase_jet_exponential_rate
    {Ω : Type*} [MeasurableSpace Ω]
    {r p a a₁ b η ε γ : ℝ} (hr : 0 < r) (hp : 0 < p) (hp₁ : p ≤ 1)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hab : a₁ < b) (hη : 0 < η) (hγ : 0 < γ)
    (hε : ε ≤ η / 16) (hGap : 8 * η ≤ b - a₁)
    (hBase : 1 ≤ 16 * Real.exp 1 * b / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * b / η) + 9 * η ^ 2 / a₁ +
      (Real.log (1 + 4 * b) + 1) * ε ≤ γ / 2)
    {L : ℝ} (hL : 0 < L) :
    ∃ T > 0, ∃ H ≥ 1, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hξm : ∀ i, Measurable (ξ i))
      (α : ℕ → ℝ) (hα : ∀ i, |α i| = 1)
      (hν : ∀ i z, (μ.map (ξ i)).real (Icc (z - r) (z + r)) ≤ 1 - p),
      ∀ t h : ℝ, 0 < t → t ≤ T → H ≤ h →
      ∀ E J D : Finset ℕ,
        (E.card : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h →
        2 * J.card + 8 ≤ ⌊t⁻¹⌋₊ → kacOriginJetSupport t a b h \ J ⊆ D →
        let w := fun j : Fin ⌊η * h⌋₊ => fun i : ℕ => (finiteExponentFilter E).eval (i : ℝ) *
          kacLogDerivativeWeight t (⌈a₁ * h⌉₊ + j.val) i /
            filteredLogDerivativeScale (finiteExponentFilter E) (kacOriginJetSupport t a b h) t (⌈a₁ * h⌉₊ + j.val)
        ∀ z : Fin ⌊η * h⌋₊ → ℝ,
          μ.real {ω | ∀ j, |linearCoefficientJet (maskedPhaseLinearWeight w α J) D (fun i => ξ i ω) j - z j| ≤
            Real.exp (-γ * h)} ≤ Real.exp (-(L * h)) := by
  obtain ⟨T, hT, H, hH, hUniform⟩ := uniform_admissible_filtered_jet_exponential_rate (Ω := Ω)
    hr hp hp₁ ha₁ ha hab hη hγ hε hGap hBase hExponent hL
  refine ⟨T, hT, H, hH, ?_⟩
  intro μ hμ ξ hξ hξm α hα hν t h ht htT hHh E J D hLoss hHoles hD
  let Y := phaseCoefficientArray ξ α
  have hY := phaseCoefficientArray_independent ξ hξ α
  have hYm := phaseCoefficientArray_measurable ξ hξm α
  have hYν := phaseCoefficientArray_interval_nonconcentration ξ hξm α hα hν
  have hRate := hUniform μ Y hY hYm hYν
  dsimp only
  intro z
  have hD' : kacOriginJetSupport t a b h \ J ⊆ D \ J := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hD hi, (Finset.mem_sdiff.mp hi).2⟩
  have h := hRate t h ht htT hHh E J (D \ J) hLoss hHoles hD' z
  simpa only [filteredNormalizedLogJet, linearCoefficientJet_masked_phase_eq, phaseCoefficientArray] using h

end KacFiniteMomentLimitSet
