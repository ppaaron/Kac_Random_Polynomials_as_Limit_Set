import KacFiniteMomentLimitSet.CommonAnalyticApproximation
import KacFiniteMomentLimitSet.SparseAnalyticRows
import KacFiniteMomentLimitSet.ComplexGaussianRepresentation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def analyticRowRemainder (X : ℕ → ℝ) (G : ℤ → ℝ) (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) : ℂ :=
  smallReversedComplexSection X m p n σ z - complexGaussianDegreeRaw n G σ z

theorem fullReversedComplexSection_sparse_representation (X : ℕ → ℝ) (G : ℤ → ℝ)
    (m : ℕ) (p : ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) :
    fullReversedComplexSection X n σ z = complexGaussianDegreeRaw n G σ z +
      largeReversedComplexSection X m p n σ z + analyticRowRemainder X G m p n σ z :=
  fullReversedComplexSection_representation X G m p n σ z

set_option maxHeartbeats 1200000 in
theorem finite_moment_common_path_sparse_representation
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p κ : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (q : ℕ → ℝ) (hq : ∀ b, 1 ≤ q b)
    (hqSmall : ∀ᶠ b : ℕ in atTop, q b ≤ dyadicLogScale b ^ ((1 - κ) / 2)) (D : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∃ d : ℕ → ℕ, ∃ R : Measure (CommonSignedFiniteMomentSpace d), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R (iidCoefficientMeasure ν) ∧
      ∃ G : ℕ → CommonSignedFiniteMomentSpace d → ℤ → ℝ,
        (∀ b, MeasurePreserving (G b) R gaussianBilateralMeasure) ∧
        (∀ᶠ b : ℕ in atTop, IndepFun
          (fun ω : CommonSignedFiniteMomentSpace d => fun i =>
            revealedCoefficient ((dyadicSparseScale q b : ℝ) ^ (2 / (p + 2))) (ω.1 i)) (G b) R) ∧
        ∀ᵐ ω ∂ R,
          (∀ b n : ℕ, ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 →
            AnalyticAt ℂ (complexGaussianDegreeRaw n (G b ω) σ) z ∧
            AnalyticAt ℂ (analyticRowRemainder ω.1 (G b ω) (dyadicSparseScale q b) p n σ) z) ∧
          (∀ b n : ℕ, ∀ σ : ℝ, |σ| = 1 → ∀ t : ℝ,
            complexGaussianDegreeRaw n (G b ω) σ (t : ℂ) = (gaussianDegreeProcess n (σ * t) (G b ω) : ℂ)) ∧
          ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
            ((retainedSupport (dyadicSparseScale q b) p n ω.1).card : ℝ) < A * q b ∧
            ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ,
              z.re ∈ Icc (Real.log (dyadicSparseScale q b : ℝ) / 2) (gaussianCoreRight (dyadicLogScale b)) →
                |z.im| ≤ 1 / 4 →
                ‖analyticRowRemainder ω.1 (G b ω) (dyadicSparseScale q b) p n σ z‖ ≤
                  Real.exp (-D * dyadicLogScale b ^ κ) := by
  obtain ⟨d, R, hR, hX, G, hG, hData, hApprox⟩ := finite_moment_common_path_analytic_approximation
    hp hp₁ hM hMean hSecond hκ hκ₁ q hq hqSmall D
  letI : IsProbabilityMeasure R := hR
  obtain ⟨A, hA, hSparse⟩ := ae_actual_block_retained_support_bound hp hM q (fun b => zero_lt_one.trans_le (hq b))
  have hSparseR := hX.quasiMeasurePreserving.ae hSparse
  have hAnalytic : ∀ᵐ ω ∂ R, ∀ b n : ℕ, ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 →
      AnalyticAt ℂ (complexGaussianDegreeRaw n (G b ω) σ) z :=
    ae_all_iff.mpr (fun b => (hG b).quasiMeasurePreserving.ae complexGaussianDegreeRaw_analytic_ae)
  have hReal : ∀ᵐ ω ∂ R, ∀ b n : ℕ, ∀ σ : ℝ, |σ| = 1 → ∀ t : ℝ,
      complexGaussianDegreeRaw n (G b ω) σ (t : ℂ) = (gaussianDegreeProcess n (σ * t) (G b ω) : ℂ) :=
    ae_all_iff.mpr (fun b => (hG b).quasiMeasurePreserving.ae complexGaussianDegreeRaw_real_agreement_ae)
  refine ⟨A, hA, d, R, hR, hX, G, hG, hData, ?_⟩
  filter_upwards [hApprox, hSparseR, hAnalytic, hReal] with ω hApprox hSparse hAnalytic hReal
  refine ⟨?_, hReal, ?_⟩
  · intro b n σ hσ z hx hy
    refine ⟨hAnalytic b n σ hσ z hx hy, ?_⟩
    exact (complexNormalizedSection_analytic
      (fun j => σ ^ j * (truncationSet (sparseCutoff (dyadicSparseScale q b) p j)).indicator id (ω.1 (n - j))) n hx hy).sub
        (hAnalytic b n σ hσ z hx hy)
  · filter_upwards [hApprox, hSparse] with b hApprox hSparse
    intro n hn
    exact ⟨hSparse n hn, fun σ hσ z hz hy => hApprox σ hσ n hn z hz hy⟩

end KacFiniteMomentLimitSet
