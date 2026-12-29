import KacChapterSeven.StageBlockApprox
import KacSecondMomentLimitSet.SecondMomentGaussianRepresentation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentGaussianRepresentation.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory ProbabilityTheory Set Finset Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_gaussian_analytic_representation
    {V : ℝ}
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1)
    {C₀ D δ : ℝ} (hC₀ : 0 ≤ C₀) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ ε > 0, ∀ ρ ≥ 0, ρ ≤ 1 / 4 → ∀ η₁ > 0,
      ∃ cut p : ℝ, 0 < cut ∧ 0 < p ∧ ∀ N₀ : ℕ, ∃ m₀ : ℕ+,
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
          ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure β cut n) ≤ p) →
      ∀ (K N : ℕ) (u v : ℝ), 0 ≤ T → (K : ℝ) ≤ C₀ * T → Real.exp T ≤ (N : ℝ) →
          N + 1 ≤ growingBlockStart (geometricBlockLength m₀) K → u ≤ v → ρ ≤ u →
          (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ u - ρ → v + ρ ≤ gaussianCoreRight T →
          ∃ E : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))), MeasurableSet E ∧
            (Measure.infinitePi (fun _ : ℕ => Q)).real E ≤ C * Real.exp (-(D * T)) ∧
            ∀ sample ∉ E, ∀ σ : Bool,
              ∃ G : Set ℝ, IsCompact G ∧ G ⊆ Icc u v ∧ (connectedComponentsOfSet G).Finite ∧
                ((connectedComponentsOfSet G).ncard : ℝ) ≤ η₁ * T + 1 ∧
                ∃ F : Finset (Fin (realIntervalCellCount u v 1)), (F.card : ℝ) ≤ δ * T ∧
                  (∀ x ∈ Icc u v, x ∉ G → ∃ i ∈ F,
                    x ∈ Icc (realIntervalCellLeft u 1 i.val) (realIntervalCellLeft u 1 i.val + 1)) ∧
                  ∀ c e : ℝ, c ≤ e → Icc c e ⊆ G → ∃ P : ℝ[X], P.natDegree ≤ q ∧
                    ∀ z ∈ closedRealTube c e ρ,
                      ‖(Complex.cosh z)⁻¹ *
                          (kacPolynomial (geometricOriginalPath m₀ sample) N).eval₂ Complex.ofRealHom ((β σ : ℂ) * Complex.tanh z) -
                        gaussianComplexSechSeries (signedKacCoefficients (β σ) (geometricGaussianPath m₀ sample)) z -
                        (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤ ε := by
  classical
  obtain ⟨q, hq, hRepresentation⟩ := stage_geometric_polynomial_representation (V := V) β hβ hC₀ hD hδ
  refine ⟨q, hq, ?_⟩
  intro ε hε ρ hρ hρsmall η₁ hη₁
  obtain ⟨cut,p,hcut,hp,hP⟩ := hRepresentation (ε / 2) (half_pos hε) ρ hρ hρsmall η₁ hη₁
  obtain ⟨C, hC, hApprox⟩ := gaussian_forward_core_fixed_precision (half_pos hε) hD
  refine ⟨cut,p,hcut,hp,?_⟩
  intro N₀
  obtain ⟨m₀,hPoly⟩ := hP N₀
  refine ⟨m₀, C + 2, by positivity, ?_⟩
  filter_upwards [hApprox] with T hApprox
  intro ν _ hν Q hCouple hPrefix
  have ⟨hQ,_,hGaussian⟩ := hCouple
  letI : IsProbabilityMeasure Q := hQ
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hG := geometricGaussianPath_preserving hGaussian m₀
  intro K N u v hT hK hN hEnd huv hu hInitial hv
  obtain ⟨E₀, hE₀, hP₀, hGood₀⟩ := hPoly ν hν Q hCouple hPrefix K N u v T hT hK hEnd huv hu hInitial
  obtain ⟨E₁, hE₁, hP₁, hGood₁⟩ := hApprox N hN
  let E := E₀ ∪ geometricGaussianPath m₀ ⁻¹' E₁
  have hP₁' : R.real (geometricGaussianPath m₀ ⁻¹' E₁) ≤ C * Real.exp (-(D * T)) :=
    (measureReal_preimage_le_of_preserving hG E₁).trans hP₁
  refine ⟨E, hE₀.union (hE₁.preimage hG.measurable),
    (measureReal_union_le _ _).trans ((add_le_add hP₀ hP₁').trans_eq (by ring)), ?_⟩
  intro sample hSample σ
  have hNo₀ : sample ∉ E₀ := fun h => hSample (Or.inl h)
  have hNo₁ : geometricGaussianPath m₀ sample ∉ E₁ := fun h => hSample (Or.inr h)
  obtain ⟨G, hCompact, hInside, hFinite, hComponents, F, hF, hCover, hPiece⟩ := hGood₀ sample hNo₀ σ
  refine ⟨G, hCompact, hInside, hFinite, hComponents, F, hF, hCover, ?_⟩
  intro c e hce hSub
  obtain ⟨P, hP, hError⟩ := hPiece c e hce hSub
  refine ⟨P, hP, ?_⟩
  have hc : u ≤ c := (hInside (hSub ⟨le_rfl, hce⟩)).1
  have he : e ≤ v := (hInside (hSub ⟨hce, le_rfl⟩)).2
  intro z hz
  have hCoordinates := closed_real_tube_coordinate_bounds hz
  have hx : 0 ≤ z.re := by linarith only [hCoordinates.1, hc, hu]
  have hy : |z.im| ≤ 1 / 4 := hCoordinates.2.2.trans hρsmall
  have hRight : z.re ≤ gaussianCoreRight T := by linarith only [hCoordinates.2.1, he, hv]
  have hTail := hGood₁ (geometricGaussianPath m₀ sample) hNo₁ (β σ) (hβ σ) z hx hy hRight
  have hIdentity (A B V P : ℂ) : A - V - P = (A - B - P) - (V - B) := by ring
  rw [hIdentity _ ((Complex.cosh z)⁻¹ *
    (kacPolynomial (geometricGaussianPath m₀ sample) N).eval₂ Complex.ofRealHom ((β σ : ℂ) * Complex.tanh z))]
  apply (norm_sub_le _ _).trans
  have hError' := hError z hz
  rw [mul_sub] at hError'
  exact (add_le_add hError' hTail).trans_eq (by ring)

end KacChapterSeven
