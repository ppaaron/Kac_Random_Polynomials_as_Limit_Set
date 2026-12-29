import KacSecondMomentLimitSet.FiniteIidKacField
import KacSecondMomentLimitSet.CompactFiniteCoordinateGood

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem finite_iid_kac_field_congr_coordinates (J : Finset ℕ) {ξ g : ℕ → ℝ}
    (h : finiteSetVector J ξ = finiteSetVector J g) (σ : ℝ) (z : ℂ) :
    finiteIidKacField J σ ξ z = finiteIidKacField J σ g z := by
  apply sum_congr rfl
  intro j hj
  have hValue : ξ j = g j := congrFun h ⟨j,hj⟩
  rw [hValue]

theorem finite_iid_field_compact_good_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (J : Finset ℕ) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) {δ ε : ℝ}
    (hProb : (iidCoefficientMeasure ν).real E ≤ δ) (hε : 0 < ε)
    (Good : (ℝ → ℂ → ℂ) → Prop)
    (hGood : ∀ ξ ∉ E, Good (fun σ z => finiteIidKacField J σ ξ z)) :
    ∃ B : Set (J → ℝ), IsCompact B ∧ MeasurableSet B ∧
      1-δ-ε ≤ (finiteSetVectorMeasure ν J).real B ∧
      ∀ ξ : ℕ → ℝ, finiteSetVector J ξ ∈ B → Good (fun σ z => finiteIidKacField J σ ξ z) := by
  have hInvariant : ∀ ξ g, finiteSetVector J ξ = finiteSetVector J g →
      Good (fun σ z => finiteIidKacField J σ ξ z) → Good (fun σ z => finiteIidKacField J σ g z) := by
    intro ξ g hSame hG
    have hFun : (fun σ z => finiteIidKacField J σ ξ z) = (fun σ z => finiteIidKacField J σ g z) := by
      funext σ z
      exact finite_iid_kac_field_congr_coordinates J hSame σ z
    rwa [hFun] at hG
  obtain ⟨B,hCompact,hB,hLower,hCert⟩ := finite_coordinate_compact_good_certificate (ν := ν) J hE.compl
    (fun ξ hξ => hGood ξ hξ) hInvariant hε
  refine ⟨B,hCompact,hB,?_,hCert⟩
  have hCompl : (iidCoefficientMeasure ν).real Eᶜ = 1-(iidCoefficientMeasure ν).real E := by
    rw [measureReal_compl hE,probReal_univ]
  rw [hCompl] at hLower
  exact (by linarith only [hProb] : 1-δ-ε ≤ 1-(iidCoefficientMeasure ν).real E-ε).trans hLower

end KacSecondMomentLimitSet
