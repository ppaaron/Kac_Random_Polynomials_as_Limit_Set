import KacSecondMomentLimitSet.SignedLagBandProfileTransfer
import KacSecondMomentLimitSet.CompactMarginalCertificate
import KacSecondMomentLimitSet.SignedGaussianAnalyticPaths

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem lag_band_profile_certificate_from_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν) (hGaussian : Q.map Prod.snd = gaussianCoefficientMeasure)
    (β : Bool → ℝ) (hβ : ∀ s, |β s| = 1) (m N : ℕ) {b a L c τ κ c₀ ρ η δ : ℝ}
    (hδ : 0 < δ) (hBudget : 4*η ≤ Real.exp (-c₀*L^κ))
    {A GBad : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hGBad : MeasurableSet GBad)
    (hWitness : ∀ g ∈ A, GaussianSignedProfileWitness β b a L c τ κ c₀ ρ g)
    {CBad : Set ((ℕ → ℝ) × (ℕ → ℝ))} (hCBad : MeasurableSet CBad)
    (hStrip : ∀ z ∈ closedRealTube (a+b) (a+b+L) ρ, 0 ≤ z.re ∧ |z.im| ≤ 1/4)
    (hCoupling : ∀ ω ∉ CBad, ∀ s : Bool, ∀ z ∈ closedRealTube (a+b) (a+b+L) ρ,
      ‖lagBandComplexField (signedKacCoefficients (β s) ω.1) m N z-
        lagBandComplexField (signedKacCoefficients (β s) ω.2) m N z‖ ≤ η)
    (hTail : ∀ g ∉ GBad, ∀ s : Bool, ∀ z ∈ closedRealTube (a+b) (a+b+L) ρ,
      ‖gaussianComplexSechSeries (signedKacCoefficients (β s) g) z-
        lagBandComplexField (signedKacCoefficients (β s) g) m N z‖ ≤ η)
    (Extra : (Fin (N+1) → ℝ) → Prop)
    (hExtra : ∀ ω, ω ∉ CBad → ω.2 ∉ GBad → Extra (lagBandVector m N ω.1)) :
    ∃ B : Set (Fin (N+1) → ℝ), IsCompact B ∧ MeasurableSet B ∧
      gaussianCoefficientMeasure.real A-Q.real CBad-gaussianCoefficientMeasure.real GBad-δ ≤
        (lagBandVectorMeasure ν m N).real B ∧
      ∀ v ∈ B, SignedLagBandCertificate β m b a L c τ (2*η) ρ v ∧ Extra v := by
  have hPresG : MeasurePreserving Prod.snd Q gaussianCoefficientMeasure := ⟨measurable_snd,hGaussian⟩
  obtain ⟨E₀,hE₀,hNull,hPaths⟩ := measurable_exception_of_ae (signed_gaussian_complex_paths_ae β hβ)
  let Bad : Set ((ℕ → ℝ) × (ℕ → ℝ)) := CBad ∪ Prod.snd ⁻¹' (GBad ∪ E₀)
  have hBad : MeasurableSet Bad := hCBad.union (measurable_snd (hGBad.union hE₀))
  have hBadProb : Q.real Bad ≤ Q.real CBad+gaussianCoefficientMeasure.real GBad := by
    have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by simp only [Measure.real,hNull,ENNReal.toReal_zero]
    calc
      _ ≤ Q.real CBad+Q.real (Prod.snd ⁻¹' (GBad ∪ E₀)) := measureReal_union_le _ _
      _ = Q.real CBad+gaussianCoefficientMeasure.real (GBad ∪ E₀) := by
        rw [hPresG.measureReal_preimage (hGBad.union hE₀).nullMeasurableSet]
      _ ≤ Q.real CBad+(gaussianCoefficientMeasure.real GBad+gaussianCoefficientMeasure.real E₀) :=
        add_le_add (le_refl _) (measureReal_union_le _ _)
      _ = _ := by rw [hNullReal,add_zero]
  let Good (v : Fin (N+1) → ℝ) : Prop := SignedLagBandCertificate β m b a L c τ (2*η) ρ v ∧ Extra v
  have hGood : ∀ ω, ω.2 ∈ A → ω ∉ Bad → Good (lagBandVector m N ω.1) := by
    intro ω hωA hω
    have hNoC : ω ∉ CBad := fun h => hω (Or.inl h)
    have hNoG : ω.2 ∉ GBad := fun h => hω (Or.inr (Or.inl h))
    have hNo₀ : ω.2 ∉ E₀ := fun h => hω (Or.inr (Or.inr h))
    have hPath := hPaths ω.2 hNo₀
    refine ⟨signed_lag_band_profile_transfer (hWitness ω.2 hωA) (fun s => (hPath s).1)
      (fun s => (hPath s).2) hStrip ?_ (by linarith only [hBudget]),hExtra ω hNoC hNoG⟩
    intro s z hz
    have hTriangle := dist_triangle (lagBandComplexField (signedKacCoefficients (β s) ω.1) m N z)
      (lagBandComplexField (signedKacCoefficients (β s) ω.2) m N z)
      (gaussianComplexSechSeries (signedKacCoefficients (β s) ω.2) z)
    simp only [dist_eq_norm] at hTriangle
    have hTailBound := hTail ω.2 hNoG s z hz
    rw [norm_sub_rev] at hTailBound
    exact hTriangle.trans (by linarith only [hCoupling ω hNoC s z hz,hTailBound])
  obtain ⟨B,hCompact,hB,hProb,hCert⟩ := compact_marginal_certificate_from_good_event
    (P := Q) ((continuous_lagBandVector m N).comp continuous_fst) hPresG hA hBad hGood hδ
  refine ⟨B,hCompact,hB,?_,hCert⟩
  have hLower : gaussianCoefficientMeasure.real A-Q.real CBad-gaussianCoefficientMeasure.real GBad-δ ≤
      gaussianCoefficientMeasure.real A-Q.real Bad-δ := by linarith only [hBadProb]
  change gaussianCoefficientMeasure.real A-Q.real Bad-δ ≤
    (Q.map (fun ω => lagBandVector m N ω.1)).real B at hProb
  rw [lag_band_vector_coupling_marginal hFirst] at hProb
  exact hLower.trans hProb

end KacSecondMomentLimitSet
