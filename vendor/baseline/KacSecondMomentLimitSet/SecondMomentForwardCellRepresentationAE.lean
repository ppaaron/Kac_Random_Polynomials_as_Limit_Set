import KacSecondMomentLimitSet.SecondMomentCommonCellRepresentation
import KacSecondMomentLimitSet.GaussianDyadicCoreApproximationAE
import KacSecondMomentLimitSet.ForwardCoreGeometry

set_option autoImplicit false

open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem second_moment_forward_cell_representation_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hρSmall : ρ ≤ 1 / 2000) :
    ∃ m₀ : ℕ+, ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ᵐ sample ∂Measure.infinitePi (fun _ : ℕ => Q), ∀ᶠ b : ℕ in atTop,
        ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : Bool,
          ∃ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))), (F.card : ℝ) ≤ δ * dyadicLogScale b ∧
            ∀ j ∉ F, ∀ z ∈ closedRealTube
              (3 * Real.log (dyadicLogScale b) + (j.val : ℝ)) (3 * Real.log (dyadicLogScale b) + (j.val : ℝ) + 1) ρ,
              ‖(Complex.cosh z)⁻¹ * (kacPolynomial (geometricOriginalPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z) -
                gaussianComplexSechSeries (signedKacCoefficients (rowSign σ) (geometricGaussianPath m₀ sample)) z‖ ≤ ε := by
  classical
  obtain ⟨m₀, Q, hQ, hFirst, hGaussian, hRep⟩ := second_moment_common_deleted_cell_representation
    hM hMean hSecond rowSign rowSign_abs (by norm_num : (0 : ℝ) ≤ 10) (half_pos hε) hδ hρ
    (show ρ ≤ 1 / 4 by linarith only [hρSmall])
  letI : IsProbabilityMeasure Q := hQ
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hG := geometricGaussianPath_preserving hGaussian m₀
  have hCommon : ∀ᵐ sample ∂ R, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : Bool,
        ∃ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))), (F.card : ℝ) ≤ δ * dyadicLogScale b ∧
          ∀ j ∉ F, ∀ z ∈ closedRealTube
            (3 * Real.log (dyadicLogScale b) + (j.val : ℝ)) (3 * Real.log (dyadicLogScale b) + (j.val : ℝ) + 1) ρ,
            ‖(Complex.cosh z)⁻¹ *
              ((kacPolynomial (geometricOriginalPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z) -
                (kacPolynomial (geometricGaussianPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z))‖ ≤ ε / 2 := by
    have hSum : Summable (fun b => Real.exp (-dyadicLogScale b) + Real.exp (-(δ / 32 * dyadicLogScale b))) := by
      have h₀ : Summable (fun b => Real.exp (-dyadicLogScale b)) := by
        simpa only [neg_one_mul] using summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)
      have h₁ : Summable (fun b => Real.exp (-(δ / 32 * dyadicLogScale b))) := by
        simpa only [neg_mul] using summable_dyadicLogScale_exp (show 0 < δ / 32 by positivity)
      exact h₀.add h₁
    apply ae_eventually_of_eventually_summable_exceptions _ _ hSum
    filter_upwards [eventually_forward_core_geometry m₀ hρSmall, eventually_ge_atTop (1 : ℕ)] with b hGeom hb
    obtain ⟨E, _hE, hP, hGood⟩ := hRep (b + 2) (secondMomentCoreCellCount (dyadicLogScale b))
      (3 * Real.log (dyadicLogScale b)) (dyadicLogScale b) hGeom.1 (dyadic_geometric_block_budget hb) hGeom.2.1 hGeom.2.2.1
    exact ⟨E, hP, fun sample hs n hn σ => hGood sample hs n (dyadic_geometric_degree_cover m₀ hn) σ⟩
  refine ⟨m₀, Q, hQ, hFirst, hGaussian, ?_⟩
  filter_upwards [hCommon, hG.quasiMeasurePreserving.ae (gaussian_forward_dyadic_core_approximation_ae (half_pos hε))]
    with sample hCommonSample hGaussianSample
  filter_upwards [hCommonSample, hGaussianSample, eventually_forward_core_geometry m₀ hρSmall] with b hCommonB hGaussianB hGeom
  intro n hn σ
  obtain ⟨F, hF, hApprox⟩ := hCommonB n hn σ
  refine ⟨F, hF, ?_⟩
  intro j hj z hz
  have hBounds := closed_real_tube_coordinate_bounds hz
  have hx : 0 ≤ z.re := by linarith only [hBounds.1, hGeom.2.1, Nat.cast_nonneg (α := ℝ) j.val]
  have hy : |z.im| ≤ 1 / 4 := hBounds.2.2.trans (by linarith only [hρSmall])
  have hIndex : (j.val : ℝ) + 1 ≤ (secondMomentCoreCellCount (dyadicLogScale b) : ℝ) := by exact_mod_cast j.isLt
  have hRight : z.re ≤ gaussianCoreRight (dyadicLogScale b) := by linarith only [hBounds.2.1, hGeom.2.2.2.1, hIndex]
  have hTail := hGaussianB n hn (rowSign σ) (rowSign_abs σ) z hx hy hRight
  have hFinite := hApprox j hj z hz
  have hIdentity (A B S : ℂ) : A - S = (A - B) - (S - B) := by ring
  rw [hIdentity _ ((Complex.cosh z)⁻¹ *
    (kacPolynomial (geometricGaussianPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z))]
  rw [mul_sub] at hFinite
  exact (norm_sub_le _ _).trans ((add_le_add hFinite hTail).trans_eq (by ring))

end KacSecondMomentLimitSet
