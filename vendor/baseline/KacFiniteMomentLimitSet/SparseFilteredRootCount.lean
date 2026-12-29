import KacFiniteMomentLimitSet.SparseEulerFiltering
import KacFiniteMomentLimitSet.AnalyticRealRegularity

set_option autoImplicit false

open Polynomial Set Filter MeasureTheory KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sparse_filtered_finite_and_root_count_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ k : ℕ, ∀ c : Fin k → ℝ, ∀ n : Fin k → ℕ,
      ∀ F H : ℂ → ℂ, ∀ a b : ℝ, 2 ≤ a →
      (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
      (∀ u : ℝ, 0 < u → (F (u : ℂ)).im = 0) →
      (∀ u ∈ Icc a b, AnalyticAt ℂ H (u : ℂ)) →
      (∀ u ∈ Icc a b, F =ᶠ[𝓝 (u : ℂ)]
        (fun z => gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z)) →
      {u | u ∈ Icc a b ∧
        (filteredGaussianComplexProcess (sparseAnnihilator n) sample + filteredJetPerturbation k (sparseAnnihilator n) H) (u : ℂ) = 0}.Finite →
      {u | u ∈ Icc a b ∧ F (u : ℂ) = 0}.Finite ∧
        {u | u ∈ Icc a b ∧ F (u : ℂ) = 0}.ncard ≤
          {u | u ∈ Icc a b ∧
            (filteredGaussianComplexProcess (sparseAnnihilator n) sample +
              filteredJetPerturbation k (sparseAnnihilator n) H) (u : ℂ) = 0}.ncard + k := by
  filter_upwards [sparse_filtered_gaussian_identity_ae] with sample hIdentity
  intro k c n F H a b ha hF hReal hH hLocal hFinite
  let raw : ℂ → ℂ := fun z => Complex.cosh z * F z
  let final : ℂ → ℂ := filteredGaussianComplexProcess (sparseAnnihilator n) sample +
    filteredJetPerturbation k (sparseAnnihilator n) H
  have haPos : 0 < a := by linarith only [ha]
  have hRawAnalytic : ∀ u : ℝ, 0 < u → AnalyticAt ℂ raw (u : ℂ) :=
    fun u hu => Complex.analyticAt_cosh.mul (hF u hu)
  have hRawReal : ∀ u : ℝ, 0 < u → (raw (u : ℂ)).im = 0 := by
    intro u hu
    simp only [raw, ← Complex.ofReal_cosh, Complex.mul_im, Complex.ofReal_im,
      hReal u hu, mul_zero, zero_mul, add_zero]
  have hFinalEq (u : ℝ) (hu : u ∈ Icc a b) :
      complexPolynomialTanhEuler k (sparseAnnihilator n) raw (u : ℂ) /
        Complex.sqrt (filteredComplexVariance (sparseAnnihilator n) (u : ℂ)) = final (u : ℂ) := by
    have he : raw =ᶠ[𝓝 (u : ℂ)] (fun z => Complex.cosh z *
        (gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z)) := by
      filter_upwards [hLocal u hu] with z hz
      dsimp only [raw]
      rw [hz]
    rw [complexPolynomialTanhEuler_congr k _ he]
    exact hIdentity k c n H (u : ℂ) (by simpa only [Complex.ofReal_re] using haPos.trans_le hu.1)
      (by simp) (hH u hu)
  have hDen (u : ℝ) (hu : u ∈ Icc a b) :
      Complex.sqrt (filteredComplexVariance (sparseAnnihilator n) (u : ℂ)) ≠ 0 := by
    have hV := filteredGaussianVariance_positive (sparseAnnihilator_nonzero n) (ha.trans hu.1)
    rw [filteredComplexVariance_ofReal, Complex.sqrt_of_nonneg (by exact_mod_cast hV.le), Complex.ofReal_re]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hV).ne'
  have hRoots : {u | u ∈ Icc a b ∧ complexPolynomialTanhEuler k (sparseAnnihilator n) raw (u : ℂ) = 0} =
      {u | u ∈ Icc a b ∧ final (u : ℂ) = 0} := by
    ext u
    constructor
    · rintro ⟨hu, hz⟩
      exact ⟨hu, by rw [← hFinalEq u hu, hz, zero_div]⟩
    · rintro ⟨hu, hz⟩
      have hh := (hFinalEq u hu).trans hz
      exact ⟨hu, (div_eq_zero_iff.mp hh).resolve_right (hDen u hu)⟩
  have hFinal : {u | u ∈ Icc a b ∧ complexPolynomialTanhEuler k
      (eulerAnnihilator (sparseExponentSequence n) k) raw (u : ℂ) = 0}.Finite := by
    change {u | u ∈ Icc a b ∧ complexPolynomialTanhEuler k (sparseAnnihilator n) raw (u : ℂ) = 0}.Finite
    rw [hRoots]
    exact hFinite
  have hBound := polynomialEuler_distinct_root_loss (sparseExponentSequence n) k
    haPos hRawAnalytic hRawReal hFinal
  have hRawRoots : {u | u ∈ Icc a b ∧ raw (u : ℂ) = 0} =
      {u | u ∈ Icc a b ∧ F (u : ℂ) = 0} := by
    ext u
    have hc : Complex.cosh (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
    simp only [Set.mem_setOf_eq, raw, mul_eq_zero, hc, false_or]
  rw [hRawRoots] at hBound
  refine ⟨hBound.1, hBound.2.trans ?_⟩
  change {u | u ∈ Icc a b ∧ complexPolynomialTanhEuler k (sparseAnnihilator n) raw (u : ℂ) = 0}.ncard + k ≤ _
  rw [hRoots]

theorem sparse_filtered_distinct_root_count_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ k : ℕ, ∀ c : Fin k → ℝ, ∀ n : Fin k → ℕ,
      ∀ F H : ℂ → ℂ, ∀ a b : ℝ, 2 ≤ a →
      (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
      (∀ u : ℝ, 0 < u → (F (u : ℂ)).im = 0) →
      (∀ u ∈ Icc a b, AnalyticAt ℂ H (u : ℂ)) →
      (∀ u ∈ Icc a b, F =ᶠ[𝓝 (u : ℂ)]
        (fun z => gaussianComplexSechSeries sample z + sparseComplexTanhProfile c n z + H z)) →
      RegularAnalyticRealInterval
        (filteredGaussianComplexProcess (sparseAnnihilator n) sample + filteredJetPerturbation k (sparseAnnihilator n) H) a b →
      {u | u ∈ Icc a b ∧ F (u : ℂ) = 0}.Finite ∧
        {u | u ∈ Icc a b ∧ F (u : ℂ) = 0}.ncard ≤
          analyticRealIntervalMultiplicity
            (filteredGaussianComplexProcess (sparseAnnihilator n) sample +
              filteredJetPerturbation k (sparseAnnihilator n) H) a b + k := by
  filter_upwards [sparse_filtered_finite_and_root_count_ae] with sample hCore
  intro k c n F H a b ha hF hReal hH hLocal hRegular
  have h := hCore k c n F H a b ha hF hReal hH hLocal hRegular.2
  exact ⟨h.1, h.2.trans (Nat.add_le_add_right (regular_analytic_real_interval_root_card_le hRegular) k)⟩

end KacFiniteMomentLimitSet
