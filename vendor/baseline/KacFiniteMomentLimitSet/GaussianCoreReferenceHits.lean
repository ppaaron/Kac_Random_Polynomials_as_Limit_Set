import KacFiniteMomentLimitSet.GaussianPolynomialReference
import KacFiniteMomentLimitSet.GaussianReferenceCoreError
import KacFiniteMomentLimitSet.CoreHitEvents
import KacFiniteMomentLimitSet.DyadicErrorLimit
import KacFiniteMomentLimitSet.SelectedSubsequenceLimits

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def normalizedGaussianDyadicCore (q : ℝ → ℕ) (g : ℤ → ℝ) (n : ℕ) : ℝ :=
  gaussianSignedCoreCount
    (sparseCoreLeft (dyadicLogScale (Nat.log 2 n)) (q (dyadicLogScale (Nat.log 2 n)) : ℝ))
    (sparseCoreRight (dyadicLogScale (Nat.log 2 n))) n g / Real.log (n : ℝ)

theorem exists_gaussian_dyadic_core_reference_coupling
    (q : ℝ → ℕ) (hOne : ∀ T, 1 ≤ q T) (hTop : Tendsto q atTop atTop) :
    ∃ m : Measure KacExteriorCouplingSpace, IsProbabilityMeasure m ∧
      ∃ (X : KacExteriorCouplingSpace → ℕ → ℝ) (G : KacExteriorCouplingSpace → ℤ → ℝ),
        MeasurePreserving X m gaussianCoefficientMeasure ∧ MeasurePreserving G m gaussianBilateralMeasure ∧
        ∀ᵐ ω ∂m, Tendsto (fun n : ℕ => normalizedRootCount (X ω) {x | 1 < |x|} n -
          normalizedGaussianDyadicCore q (G ω) n) atTop (𝓝 0) := by
  obtain ⟨m, hm, X, G, hX, hG, hPoly⟩ := exists_gaussian_polynomial_reference_coupling
  letI : IsProbabilityMeasure m := hm
  refine ⟨m, hm, X, G, hX, hG, ?_⟩
  have hCore := gaussian_reference_core_error_one_event (fun _ => G) (fun _ => hG) q hOne hTop
  filter_upwards [hPoly, hCore] with ω hPoly hCore
  have hDiff := normalized_dyadic_error_tendsto_zero
    (fun b n => (gaussianDegreeExteriorZeroCount n (kacMainWindowStart (15 / 16) n)
      (gaussianFiniteCoreEndpoint n) (G ω) : ℝ) -
      gaussianSignedCoreCount (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
        (sparseCoreRight (dyadicLogScale b)) n (G ω)) hCore
  have h := hPoly.add hDiff
  simpa only [sub_div, sub_add_sub_cancel, zero_add, normalizedGaussianDyadicCore] using h

theorem frequent_core_hits_of_subsequence
    (q : ℝ → ℕ) {A : Set ℕ} {g : ℤ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hSub : SubsequenceLimitAlong A (normalizedGaussianDyadicCore q g) c) :
    ∃ᶠ b : ℕ in atTop, g ∈ gaussianCoreHitSet q A c δ b := by
  have hNear := frequently_near_of_subsequence_limit_along hδ hSub
  apply frequently_atTop.mpr
  intro B
  obtain ⟨n, hn, hA, hNear⟩ := frequently_atTop.mp hNear (2 ^ B)
  have hNpos : 1 ≤ n := (Nat.one_le_pow B 2 (by norm_num)).trans hn
  have hB : B ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) hn
  refine ⟨Nat.log 2 n, hB, n, degree_mem_binary_block hNpos, hA, ?_⟩
  exact hNear

theorem gaussian_core_reference_hits
    (q : ℝ → ℕ) (hOne : ∀ T, 1 ≤ q T) (hTop : Tendsto q atTop atTop)
    (A : Set ℕ) (c : ℝ)
    (hGaussian : ∀ᵐ g ∂gaussianCoefficientMeasure,
      SubsequenceLimitAlong A (normalizedRootCount g {x | 1 < |x|}) c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ g ∂gaussianBilateralMeasure, ∃ᶠ b : ℕ in atTop, g ∈ gaussianCoreHitSet q A c δ b := by
  obtain ⟨m, hm, X, G, hX, hG, hDiff⟩ := exists_gaussian_dyadic_core_reference_coupling q hOne hTop
  letI : IsProbabilityMeasure m := hm
  have hPath : ∀ᵐ ω ∂m, ∃ᶠ b : ℕ in atTop, G ω ∈ gaussianCoreHitSet q A c δ b := by
    filter_upwards [hDiff, hX.quasiMeasurePreserving.ae hGaussian] with ω hDiff hSub
    exact frequent_core_hits_of_subsequence q hδ (subsequence_limit_along_of_tendsto_sub_zero hSub hDiff)
  have hSet : MeasurableSet {g : ℤ → ℝ | ∃ᶠ b : ℕ in atTop, g ∈ gaussianCoreHitSet q A c δ b} := by
    have hEq : {g : ℤ → ℝ | ∃ᶠ b : ℕ in atTop, g ∈ gaussianCoreHitSet q A c δ b} =
        limsup (gaussianCoreHitSet q A c δ) atTop := by
      ext g
      exact mem_limsup_iff_frequently_mem.symm
    rw [hEq]
    exact MeasurableSet.measurableSet_limsup (measurableSet_gaussianCoreHitSet q A c δ)
  have hPush := (ae_map_iff hG.measurable.aemeasurable hSet).mpr hPath
  rwa [hG.map_eq] at hPush

end KacFiniteMomentLimitSet
