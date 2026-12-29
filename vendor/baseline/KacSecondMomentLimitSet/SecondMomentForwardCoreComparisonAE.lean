import KacSecondMomentLimitSet.SecondMomentForwardCellRepresentationAE
import KacSecondMomentLimitSet.SecondMomentForwardCellMassAE
import KacSecondMomentLimitSet.GaussianCoreCellMassAE
import KacSecondMomentLimitSet.GaussianCoreCellComparisonAE
import KacFiniteMomentLimitSet.KacSparseRowBridge
import KacFiniteMomentLimitSet.DyadicBlockLifting
import KacLimitSet2611.KacPowerInnerAndEndpoints

set_option autoImplicit false

open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem second_moment_forward_core_comparison_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ+, ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ᵐ sample ∂Measure.infinitePi (fun _ : ℕ => Q), ∀ᶠ b : ℕ in atTop,
        ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : Bool,
          |(realRootCount (kacPolynomial (signedKacCoefficients (rowSign σ) (geometricOriginalPath m₀ sample)) n)
              (Icc (Real.tanh (3 * Real.log (dyadicLogScale b)))
                (Real.tanh (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)))) : ℝ) -
            (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b))
              (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ))
              (signedKacCoefficients (rowSign σ) (geometricGaussianPath m₀ sample)) : ℝ)| ≤ ε * dyadicLogScale b + 1 := by
  classical
  obtain ⟨δ₀, hδ₀, hOriginalMass⟩ := second_moment_forward_core_short_cell_ae hM hMean hSecond (half_pos hε)
  obtain ⟨δ₁, hδ₁, hGaussianMass⟩ := gaussian_core_short_cell_mass_ae (half_pos hε)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨η, hη, hComparison⟩ := gaussian_core_cell_comparison_ae (half_pos hδ)
  obtain ⟨m₀, Q, hQ, hFirst, hGaussian, hRepresentation⟩ := second_moment_forward_cell_representation_ae hM hMean hSecond hη (half_pos hδ)
    (by norm_num : (0 : ℝ) ≤ 1 / 2000) (by norm_num : (1 / 2000 : ℝ) ≤ 1 / 2000)
  letI : IsProbabilityMeasure Q := hQ
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hXMP := geometricOriginalPath_preserving hFirst m₀
  have hGMP := geometricGaussianPath_preserving hGaussian m₀
  have hComparisons : ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ σ : Bool,
      ∀ᶠ b : ℕ in atTop, ∀ X : ℂ → ℂ,
        (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z) →
        {u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
          (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.Finite →
        ∀ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
          (∀ i ∉ F, ∀ z ∈ closedRealTube (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
            (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) (1 / 2000),
            ‖X z - gaussianComplexSechSeries (signedKacCoefficients (rowSign σ) g) z‖ ≤ η) →
          ∃ B : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
            (B.card : ℝ) ≤ (δ / 2) * dyadicLogScale b + F.card ∧
            |({u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
                (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ) -
              (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b))
                (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) (signedKacCoefficients (rowSign σ) g) : ℝ)| ≤
              1 + (∑ i ∈ B, ({u | u ∈ Icc (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
                (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ)) +
                ∑ i ∈ B, (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
                  (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) (signedKacCoefficients (rowSign σ) g) : ℝ) :=
    ae_all_iff.mpr (fun σ => (signedKacCoefficients_measurePreserving (rowSign_abs σ)).quasiMeasurePreserving.ae hComparison)
  refine ⟨m₀, Q, hQ, hFirst, hGaussian, ?_⟩
  filter_upwards [hRepresentation, hXMP.quasiMeasurePreserving.ae hOriginalMass,
    hGMP.quasiMeasurePreserving.ae hGaussianMass, hGMP.quasiMeasurePreserving.ae hComparisons,
    hXMP.quasiMeasurePreserving.ae (ae_iidCoefficient_exists_ne_zero_of_secondMoment hSecond)]
    with sample hRep hRawMass hGaussMass hComp hNonzero
  obtain ⟨j₀, hj₀⟩ := hNonzero
  have hCompAll := (Finset.eventually_all (Finset.univ : Finset Bool)).mpr (fun σ _ => hComp σ)
  filter_upwards [hRep, hRawMass, hGaussMass, hCompAll,
    eventually_on_dyadic_blocks (eventually_ge_atTop j₀),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with b hRepB hRawB hGaussB hCompB hDegree hT
  intro n hn σ
  let coeff := signedKacCoefficients (rowSign σ) (geometricOriginalPath m₀ sample)
  have hPne : kacPolynomial coeff n ≠ 0 :=
    kacPolynomial_signed_ne_zero (hDegree n hn) hj₀ (abs_pos.mp (by rw [rowSign_abs]; norm_num))
  let X := complexNormalizedSection coeff n
  have hX : ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z :=
    fun _ hx hy => complexNormalizedSection_analytic coeff n hx hy
  have hXFinite : {u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
      (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.Finite := by
    simpa only [X, complexNormalizedSection_ofReal, Complex.ofReal_re] using
      kacSechEval_interval_zeroSet_finite hPne (3 * Real.log (dyadicLogScale b))
        (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ))
  obtain ⟨F, hF, hApprox⟩ := hRepB n hn σ
  have hApproxX : ∀ i ∉ F, ∀ z ∈ closedRealTube (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
      (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) (1 / 2000),
      ‖X z - gaussianComplexSechSeries (signedKacCoefficients (rowSign σ) (geometricGaussianPath m₀ sample)) z‖ ≤ η := by
    intro i hi z hz
    simpa only [X, coeff, complexNormalizedSection_eq_kacPolynomial] using hApprox i hi z hz
  obtain ⟨B, hB, hRoots⟩ := hCompB σ (mem_univ σ) X hX hXFinite F hApproxX
  have hBδ : (B.card : ℝ) ≤ δ * dyadicLogScale b := by linarith only [hB, hF]
  have hB₀ : (B.card : ℝ) ≤ δ₀ * dyadicLogScale b := hBδ.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hT)
  have hB₁ : (B.card : ℝ) ≤ δ₁ * dyadicLogScale b := hBδ.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hT)
  have hRaw := hRawB n hn σ B hB₀
  have hGauss := hGaussB σ B hB₁
  simp only [X, complexNormalizedSection_ofReal, Complex.ofReal_re,
    ncard_kacSechEval_interval_eq_realRootCount hPne] at hRoots
  exact hRoots.trans (by linarith only [hRaw, hGauss])

end KacSecondMomentLimitSet
