import KacSecondMomentLimitSet.GuardedFreshRowApproximation
import KacSecondMomentLimitSet.TranslatedSectionRootCount

set_option autoImplicit false

open MeasureTheory Set Filter KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem guarded_fresh_row_root_profiles {ν : Measure ℝ} {c τ κ ρ r : ℝ}
    (hκ : 0 < κ) (hρ : ρ ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ k B n start : ℕ,
      profileBandLagStart k (profileBandStep κ L) B ≤ n-start+1 →
      2 ≤ ((1/2)*Real.log 2)*(k : ℝ)+profileBandGuard κ L →
      ∀ p : Fin B → Bool, ∀ ξ : ℕ → ℝ,
      GuardedFreshRow ν c τ κ ρ r L k B n start p ξ →
      (∀ t : Bool, kacPolynomial (signedKacCoefficients (if t then -1 else 1) (reverseKacCoefficients n ξ)) n ≠ 0) →
      (∀ i : Fin B, ∀ t : Bool,
        ∀ z ∈ closedRealTube (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L)
          (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L) ρ,
        ‖complexNormalizedSection (signedKacCoefficients (if t then -1 else 1) (reverseKacCoefficients n ξ)) n z-
          finiteIidKacField (Finset.range (n-start+1)) (if t then -1 else 1) (freshReversedPath n start ξ) z‖ ≤ profileBandNoise κ L) →
      ∀ i : Fin B, ∀ t : Bool,
        ((if p i then c else 0)-τ)*L ≤
          (realRootCount (kacPolynomial (signedKacCoefficients (if t then -1 else 1) (reverseKacCoefficients n ξ)) n)
            (Icc (Real.tanh (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L))
              (Real.tanh (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L))) : ℝ) ∧
        (realRootCount (kacPolynomial (signedKacCoefficients (if t then -1 else 1) (reverseKacCoefficients n ξ)) n)
            (Icc (Real.tanh (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L))
              (Real.tanh (((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L+L))) : ℝ) ≤
          ((if p i then c else 0)+τ)*L := by
  filter_upwards [guarded_fresh_row_approximation (ν := ν) (c := c) (τ := τ) (r := r) hκ hρ] with L hApprox
  intro k B n start hEnd hBase p ξ hRow hPoly hPast i t
  let g := freshReversedPath n start ξ
  let σ : ℝ := if t then -1 else 1
  let a : ℝ := ((1/2)*Real.log 2)*(k+profileBandStep κ L*i.val : ℕ)+profileBandGuard κ L
  let b : ℝ := a-2
  let F (z : ℂ) := lagBandComplexField (signedKacCoefficients σ g)
    (profileBandLagStart k (profileBandStep κ L) i.val)
    (dyadicLagBandLength (k+profileBandStep κ L*i.val) (profileBandStep κ L)) (z+(b : ℂ))
  let G (z : ℂ) := complexNormalizedSection (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n (z+(b : ℂ))
  obtain ⟨A,D,hA,hD,hMem⟩ := hRow
  have hProfile : AnalyticRobustRootProfile 2 L (if p i then c else 0) τ (2*profileBandNoise κ L) ρ F := by
    have h := ((hA i).2.2.2 _ (hMem.2 i)).1 t
    simpa only [finite_lag_band_signed_field_projection,dyadic_lag_log_center,F,g,σ,b,a,profileBandLagStart] using h
  have hShift (z : ℂ) (hz : z ∈ closedRealTube 2 (2+L) ρ) : z+(b : ℂ) ∈ closedRealTube a (a+L) ρ := by
    have h := translate_closed_real_tube (b := b) hz
    convert h using 1 <;> dsimp only [b] <;> ring
  have hCore : 2 ≤ a := by
    have hNonneg : 0 ≤ ((1/2)*Real.log 2)*(profileBandStep κ L*i.val : ℕ) := by positivity
    dsimp only [a]
    push_cast at *
    nlinarith only [hBase,hNonneg]
  have hStrip (z : ℂ) (hz : z ∈ closedRealTube 2 (2+L) ρ) :=
    lag_band_tube_strip hCore (hρ.trans (by norm_num)) (hShift z hz)
  have hF : AnalyticOnNhd ℂ F (closedRealTube 2 (2+L) ρ) := by
    intro z hz
    exact (lag_band_complex_field_analytic _ _ _ (hStrip z hz).1 (hStrip z hz).2).comp
      (f := fun w : ℂ => w+(b : ℂ)) (x := z) (analyticAt_id.add analyticAt_const)
  have hG : AnalyticOnNhd ℂ G (closedRealTube 2 (2+L) ρ) := by
    intro z hz
    exact (complexNormalizedSection_analytic _ _ (hStrip z hz).1 (hStrip z hz).2).comp
      (f := fun w : ℂ => w+(b : ℂ)) (x := z) (analyticAt_id.add analyticAt_const)
  have hNear : ∀ z ∈ closedRealTube 2 (2+L) ρ, ‖G z-F z‖ ≤ 2*profileBandNoise κ L := by
    intro z hz
    have h₁ := hPast i t _ (hShift z hz)
    have h₂ := hApprox k B n start hEnd hBase p ξ ⟨A,D,hA,hD,hMem⟩ i t _ (hShift z hz)
    have hTri := dist_triangle (G z)
      (finiteIidKacField (Finset.range (n-start+1)) σ g (z+(b : ℂ))) (F z)
    simp only [dist_eq_norm] at hTri
    exact hTri.trans (by linarith only [h₁,h₂])
  have hRealF : ∀ u ∈ Icc 2 (2+L), (F (u : ℂ)).im = 0 := by
    intro u hu
    simp only [F,←Complex.ofReal_add,lag_band_complex_field_real,Complex.ofReal_im]
  have hRealG : ∀ u ∈ Icc 2 (2+L), (G (u : ℂ)).im = 0 := by
    intro u hu
    simp only [G,←Complex.ofReal_add,complexNormalizedSection_ofReal,Complex.ofReal_im]
  have hRoots := robust_root_profile_under_analytic_approximation hProfile hF hG hNear hRealF hRealG
  have hCount := translated_section_root_count (hPoly t) 2 L b
  change {u | u ∈ Icc 2 (2+L) ∧ (G (u : ℂ)).re = 0}.ncard = _ at hCount
  rw [hCount] at hRoots
  have hA : 2+b = a := by dsimp only [b]; ring
  simpa only [hA,a] using hRoots.2

end KacSecondMomentLimitSet
