import KacSecondMomentLimitSet.SecondMomentGaussianRepresentation
import KacSecondMomentLimitSet.GaussianPiecewiseIntervalComparison
import KacSecondMomentLimitSet.SecondMomentCoreCellTail
import KacFiniteMomentLimitSet.KacSparseRowBridge

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 7000000 in
theorem second_moment_core_gaussian_upper_comparison
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1)
    {A C₀ D ε : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hD : 0 < D) (hε : 0 < ε) :
    ∃ m₀ : ℕ+, ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
        ∀ (K n N : ℕ) (a : ℝ) (σ : Bool), 0 ≤ T → (K : ℝ) ≤ C₀ * T → Real.exp T ≤ (n : ℝ) →
          n + 1 ≤ growingBlockStart (geometricBlockLength m₀) K → (N : ℝ) ≤ A * T →
          3 * Real.log T ≤ a → a + (N : ℝ) + 1 / 2000 ≤ gaussianCoreRight T →
          ∃ E : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))), MeasurableSet E ∧
            (Measure.infinitePi (fun _ : ℕ => Q)).real E ≤ C * Real.exp (-(D * T)) ∧
            ∀ sample ∉ E,
              (realRootCount (kacPolynomial (signedKacCoefficients (β σ) (geometricOriginalPath m₀ sample)) n)
                (Icc (Real.tanh a) (Real.tanh (a + (N : ℝ)))) : ℝ) ≤
                gaussianIntervalZeroCount a (a + (N : ℝ))
                  (signedKacCoefficients (β σ) (geometricGaussianPath m₀ sample)) + ε * T + 1 := by
  classical
  let α (σ : Bool) (j : ℕ) := (β σ) ^ j
  have hα (σ : Bool) (j : ℕ) : |α σ j| = 1 := by dsimp only [α]; rw [abs_pow, hβ]; simp
  obtain ⟨Cmass, hCmass, δ, hδ, hMass⟩ := second_moment_core_cell_mass_control hM hMean hSecond α hα hA hε hD
  obtain ⟨q, _hq, hRepresentation⟩ := second_moment_gaussian_analytic_representation
    hM hMean hSecond β hβ hC₀ hD (show 0 < δ / 12 by positivity)
  let ρ : ℝ := 1 / 2000
  have hρ : 0 < ρ := by norm_num [ρ]
  obtain ⟨η, Cpoly, hη, hCpoly, hComparison⟩ := gaussian_piecewise_polynomial_interval_comparison q hA
    (show 0 < δ / 4 by positivity) hD hρ (by norm_num [ρ])
  let η₁ := δ / (4 * Cpoly)
  have hη₁ : 0 < η₁ := by dsimp only [η₁]; positivity
  obtain ⟨m₀, Q, hQ, hFirst, hGaussian, Crep, hCrep, hRep⟩ := hRepresentation η hη ρ hρ.le (by norm_num [ρ]) η₁ hη₁
  letI : IsProbabilityMeasure Q := hQ
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hXMP := geometricOriginalPath_preserving hFirst m₀
  have hGMP := geometricGaussianPath_preserving hGaussian m₀
  refine ⟨m₀, Q, hQ, hFirst, hGaussian, Crep + Cmass + 384, by positivity, ?_⟩
  have hInitial := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 ((1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 + ρ)))
  filter_upwards [hRep, hMass, hInitial, eventually_ge_atTop (4 * Cpoly / δ)]
    with T hRep hMass hLog hLarge
  intro K n N a σ hT hK hn hEnd hN ha hRight
  have hLogOne : 1 ≤ Real.log T := (le_max_left _ _).trans hLog
  have hLogInitial : (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 + ρ ≤ Real.log T := (le_max_right _ _).trans hLog
  have haTwo : 2 ≤ a := by linarith only [ha, hLogOne]
  have haρ : ρ ≤ a := by dsimp only [ρ]; linarith only [haTwo]
  have hInitialBound : (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ a - ρ := by linarith only [hLogInitial, hLogOne, ha]
  have hRight' : a + (N : ℝ) ≤ gaussianCoreRight T := by dsimp only [ρ] at hρ; linarith only [hRight]
  obtain ⟨Erep, hErep, hPrep, hGoodRep⟩ := hRep K n a (a + (N : ℝ)) hT hK hn hEnd
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) haρ hInitialBound hRight
  obtain ⟨Emass, hEmass, hPmass, hGoodMass⟩ := hMass N n a σ hN hn ha hRight'
  obtain ⟨Epoly, hEpoly, hPpoly, hGoodPoly⟩ := hComparison N a T haTwo hT hN
  let signedG := signedKacCoefficients (β σ) ∘ geometricGaussianPath m₀
  have hSignedMP : MeasurePreserving signedG R gaussianCoefficientMeasure :=
    (signedKacCoefficients_measurePreserving (hβ σ)).comp hGMP
  let E := (Erep ∪ geometricOriginalPath m₀ ⁻¹' Emass) ∪ signedG ⁻¹' Epoly
  have hPmass' : R.real (geometricOriginalPath m₀ ⁻¹' Emass) ≤ Cmass * Real.exp (-(D * T)) :=
    (measureReal_preimage_le_of_preserving hXMP Emass).trans hPmass
  have hPpoly' : R.real (signedG ⁻¹' Epoly) ≤ 384 * Real.exp (-(D * T)) :=
    (measureReal_preimage_le_of_preserving hSignedMP Epoly).trans hPpoly
  have hPsum := (measureReal_union_le Erep (geometricOriginalPath m₀ ⁻¹' Emass)).trans (add_le_add hPrep hPmass')
  refine ⟨E, (hErep.union (hEmass.preimage hXMP.measurable)).union (hEpoly.preimage hSignedMP.measurable),
    (measureReal_union_le _ _).trans ((add_le_add hPsum hPpoly').trans_eq (by ring)), ?_⟩
  intro sample hSample
  have hNoRep : sample ∉ Erep := fun h => hSample (Or.inl (Or.inl h))
  have hNoMass : geometricOriginalPath m₀ sample ∉ Emass := fun h => hSample (Or.inl (Or.inr h))
  have hNoPoly : signedG sample ∉ Epoly := fun h => hSample (Or.inr h)
  let coeff := signedKacCoefficients (β σ) (geometricOriginalPath m₀ sample)
  by_cases hP : kacPolynomial coeff n = 0
  · rw [hP, realRootCount_zero]
    simp only [Nat.cast_zero]
    have hCount : (0 : ℝ) ≤ (gaussianIntervalZeroCount a (a + (N : ℝ))
      (signedKacCoefficients (β σ) (geometricGaussianPath m₀ sample)) : ℝ) := Nat.cast_nonneg _
    linarith only [hCount, mul_nonneg hε.le hT]
  have hPne : kacPolynomial coeff n ≠ 0 := hP
  let X := complexNormalizedSection coeff n
  have hX : ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z :=
    fun _ hx hy => complexNormalizedSection_analytic coeff n hx hy
  have hXFinite : {u | u ∈ Icc a (a + (N : ℝ)) ∧ (X (u : ℂ)).re = 0}.Finite := by
    simpa only [X, complexNormalizedSection_ofReal, Complex.ofReal_re] using
      kacSechEval_interval_zeroSet_finite hPne a (a + (N : ℝ))
  obtain ⟨G, hCompact, hInside, hFinite, hComponents, F, hF, hDeleted, hPieces⟩ := hGoodRep sample hNoRep σ
  have hDeleted' : ∀ x ∈ Icc a (a + (N : ℝ)), x ∉ G → ∃ j ∈ F,
      x ∈ Icc (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1) := by
    simpa only [realIntervalCellLeft, one_mul] using hDeleted
  have hPieces' : ∀ c e : ℝ, c ≤ e → Icc c e ⊆ G → ∃ P : ℝ[X], P.natDegree ≤ q ∧
      ∀ z ∈ closedRealTube c e ρ, ‖X z - gaussianComplexSechSeries (signedG sample) z - complexPolynomialSechProfile P z‖ ≤ η := by
    intro c e hce hSub
    obtain ⟨P, hPdegree, hError⟩ := hPieces c e hce hSub
    refine ⟨P, hPdegree, ?_⟩
    intro z hz
    simpa only [X, coeff, signedG, Function.comp_apply, complexPolynomialSechProfile,
      complexNormalizedSection_eq_kacPolynomial] using hError z hz
  obtain ⟨Z, hZ, hRoot⟩ := hGoodPoly (signedG sample) hNoPoly X hX hXFinite G hCompact hInside hFinite
    _ F hDeleted' hPieces'
  have hConst : Cpoly ≤ (δ / 4) * T := by
    have hh := (div_le_iff₀ hδ).mp hLarge
    linarith only [hh]
  have hEta : Cpoly * η₁ = δ / 4 := by dsimp only [η₁]; field_simp [hCpoly.ne']
  have hCompMul := mul_le_mul_of_nonneg_left hComponents hCpoly.le
  have hZSmall : (Z.card : ℝ) ≤ δ * T := by
    rw [mul_add, ← mul_assoc, hEta, mul_one] at hCompMul
    linarith only [hZ, hCompMul, hF, hConst]
  have hMassBound := hGoodMass (geometricOriginalPath m₀ sample) hNoMass Z hZSmall
  simp only [X, complexNormalizedSection_ofReal, Complex.ofReal_re,
    ncard_kacSechEval_interval_eq_realRootCount hPne] at hRoot
  have hRootReal : (realRootCount (kacPolynomial coeff n) (Icc (Real.tanh a) (Real.tanh (a + (N : ℝ)))) : ℝ) ≤
      (gaussianIntervalZeroCount a (a + (N : ℝ)) (signedG sample) : ℝ) + 1 +
        ∑ i ∈ Z, (realRootCount (kacPolynomial coeff n)
          (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ) := by exact_mod_cast hRoot
  change (∑ i ∈ Z, (realRootCount (kacPolynomial coeff n)
    (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)) ≤ ε * T at hMassBound
  change (realRootCount (kacPolynomial coeff n) (Icc (Real.tanh a) (Real.tanh (a + (N : ℝ)))) : ℝ) ≤
    (gaussianIntervalZeroCount a (a + (N : ℝ)) (signedG sample) : ℝ) + ε * T + 1
  linarith only [hRootReal, hMassBound]

end KacSecondMomentLimitSet
