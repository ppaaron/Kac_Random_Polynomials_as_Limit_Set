import KacChapterSeven.ForwardApprox
import KacChapterSeven.StageZero
import KacSecondMomentLimitSet.SecondMomentForwardCoreComparisonAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentForwardCoreComparisonAE.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_forward_core_comparison
    {V : ℝ} (hv : 0 < V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cut p : ℝ, 0 < cut ∧ 0 < p ∧ ∀ N₀ : ℕ, ∃ m₀ : ℕ+,
      ∀ r > 0, ∀ᶠ m : ℕ in atTop,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure rowSign cut n) ≤ p) →
      ExceptOn (Measure.infinitePi (fun _ : ℕ => Q)) r fun sample => ∀ b ≥ m,
        ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : Bool,
          |(realRootCount (kacPolynomial (signedKacCoefficients (rowSign σ) (geometricOriginalPath m₀ sample)) n)
              (Icc (Real.tanh (3 * Real.log (dyadicLogScale b)))
                (Real.tanh (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)))) : ℝ) -
            (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b))
              (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ))
              (signedKacCoefficients (rowSign σ) (geometricGaussianPath m₀ sample)) : ℝ)| ≤ ε * dyadicLogScale b + 1 := by
  classical
  obtain ⟨δ₀, hδ₀, hOriginalMass⟩ := stage_forward_core_short_cell_ae hv (half_pos hε)
  obtain ⟨δ₁, hδ₁, hGaussianMass⟩ := gaussian_core_short_cell_mass_late (half_pos hε)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨η, hη, hComparison⟩ := gaussian_core_cell_comparison_late (half_pos hδ)
  obtain ⟨cut,p,hcut,hp,hRep⟩ := stage_forward_cell_representation (V := V) hη (half_pos hδ)
    (by norm_num : (0 : ℝ) ≤ 1 / 2000) (by norm_num : (1 / 2000 : ℝ) ≤ 1 / 2000)
  refine ⟨cut,p,hcut,hp,?_⟩
  intro N₀
  obtain ⟨m₀,hRepresentation⟩ := hRep N₀
  refine ⟨m₀,?_⟩
  intro r hr
  have hr' : 0 < r / 5 := by positivity
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp
    (dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ)))
  filter_upwards [hRepresentation _ hr',hOriginalMass _ hr',hGaussianMass _ hr',
    hComparison _ hr',eventually_ge_atTop B₀] with m hrepresentation horiginal hgauss hcompare hm
  intro ν _ hν Q hCouple hPrefix
  letI : IsProbabilityMeasure Q := hCouple.1
  have hXMP := geometricOriginalPath_preserving hCouple.2.1 m₀
  have hGMP := geometricGaussianPath_preserving hCouple.2.2 m₀
  have hh := hrepresentation ν hν Q hCouple hPrefix
  have hh₁ := (horiginal ν hν).pull hXMP
  have hh₂ := hgauss.pull hGMP
  have hh₃ (σ : Bool) := (hcompare.pull
    (signedKacCoefficients_measurePreserving (rowSign_abs σ))).pull hGMP
  have hh₄ := (stage_initial_nonzero hν).pull hXMP
  apply (hh.both (hh₁.both (hh₂.both ((hh₃ false).both ((hh₃ true).both hh₄))))).imp (by linarith only [hr])
  rintro sample ⟨hrp,hraw,hgs,hfalse,htrue,hj₀⟩ b hb n hn σ
  have hT := hB₀ b (hm.trans hb)
  have hRepB := hrp b hb
  have hRawB := hraw b hb
  have hGaussB := hgs b hb
  let coeff := signedKacCoefficients (rowSign σ) (geometricOriginalPath m₀ sample)
  have hPne : kacPolynomial coeff n ≠ 0 :=
    kacPolynomial_signed_ne_zero (Nat.zero_le n) hj₀ (abs_pos.mp (by rw [rowSign_abs]; norm_num))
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
  obtain ⟨B, hB, hRoots⟩ := show ∃ B : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
      (B.card : ℝ) ≤ δ / 2 * dyadicLogScale b + F.card ∧
      |({u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
          (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ) -
        (gaussianIntervalZeroCount (centralStart b) (centralEnd b)
          (signedKacCoefficients (rowSign σ) (geometricGaussianPath m₀ sample)) : ℝ)| ≤
        1 + (∑ i ∈ B, ({u | u ∈ Icc (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
          (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ)) +
          ∑ i ∈ B, (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
            (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1)
            (signedKacCoefficients (rowSign σ) (geometricGaussianPath m₀ sample)) : ℝ) from by
    cases σ
    · exact hfalse b hb X hX hXFinite F hApproxX
    · exact htrue b hb X hX hXFinite F hApproxX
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

end KacChapterSeven
