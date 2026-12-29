import KacFiniteMomentLimitSet.SparseComparisonDiagonal
import KacFiniteMomentLimitSet.UniformSparseSupportConstant
import KacFiniteMomentLimitSet.SparseCoreWindow
import KacFiniteMomentLimitSet.AeActualSparseBlockComparison
import KacFiniteMomentLimitSet.CommonSparseRepresentation

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem finite_moment_common_path_sparse_core_comparison
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p κ : ℝ}
    (hp : 2 < p) (hp₁ : p < 3) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hκ : 3 / 4 < κ) (hκ₁ : κ < 1) :
    ∃ q : ℝ → ℕ, Monotone q ∧ (∀ T, 1 ≤ q T) ∧ Tendsto q atTop atTop ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, (q T : ℝ) * T ^ κ ≤ η * T) ∧
      (∀ᶠ T : ℝ in atTop, (q T : ℝ) ≤ T ^ ((1 - κ) / 2)) ∧
      ∃ d : ℕ → ℕ, ∃ R : Measure (CommonSignedFiniteMomentSpace d), IsProbabilityMeasure R ∧
        MeasurePreserving Prod.fst R (iidCoefficientMeasure ν) ∧
        ∃ G : ℕ → CommonSignedFiniteMomentSpace d → ℤ → ℝ,
          (∀ b, MeasurePreserving (G b) R gaussianBilateralMeasure) ∧
          (∀ᶠ b : ℕ in atTop, IndepFun
            (fun sample : CommonSignedFiniteMomentSpace d => fun i => revealedCoefficient
              ((dyadicSparseScale (fun j => (q (dyadicLogScale j) : ℝ)) b : ℝ) ^ (2 / (p + 2))) (sample.1 i)) (G b) R) ∧
          ∀ᵐ sample ∂ R, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : ℝ, |σ| = 1 →
            (realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n sample.1)) n)
              (Icc (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))
                (Real.tanh (sparseCoreRight (dyadicLogScale b)))) : ℝ) ≤
              (gaussianIntervalZeroCount (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
                (sparseCoreRight (dyadicLogScale b)) (gaussianSignedBackwardCoefficients n σ (G b sample)) : ℝ) +
                  (1 / ((q (dyadicLogScale b) : ℝ) + 1)) * dyadicLogScale b := by
  classical
  obtain ⟨A, hA, hSparse⟩ := uniform_dyadic_retained_support_constant hp hM
  obtain ⟨q, hMono, hOne, hTop, hLoss, hDiagonal⟩ := exists_slow_sparse_gaussian_comparison A
    hκ hκ₁ (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 16) 8
  have hκPos : 0 < κ := by linarith only [hκ]
  let qN (b : ℕ) := q (dyadicLogScale b)
  let qR (b : ℕ) : ℝ := (qN b : ℝ)
  have hqOne (b : ℕ) : 1 ≤ qR b := by
    dsimp only [qR, qN]
    exact_mod_cast hOne (dyadicLogScale b)
  have hqPos (b : ℕ) : 0 < qR b := zero_lt_one.trans_le (hqOne b)
  have hDiagonalB := dyadicLogScale_tendsto.eventually hDiagonal
  have hqSmall : ∀ᶠ b : ℕ in atTop, qR b ≤ dyadicLogScale b ^ ((1 - κ) / 2) :=
    hDiagonalB.mono (fun _ hb => hb.1)
  have hqFour : ∀ᶠ b : ℕ in atTop, 4 ≤ qR b := by
    filter_upwards [(hTop.comp dyadicLogScale_tendsto).eventually (eventually_ge_atTop (4 : ℕ))]
      with b hb
    dsimp only [qR, qN]
    dsimp only [Function.comp_apply] at hb
    exact_mod_cast hb
  let a (b : ℕ) := sparseCoreLeft (dyadicLogScale b) (qR b)
  let r (b : ℕ) := sparseCoreRight (dyadicLogScale b)
  have hGeometry : ∀ᶠ b : ℕ in atTop, 2 ≤ a b ∧ a b ≤ r b ∧ r b - a b ≤ dyadicLogScale b := by
    filter_upwards [hqSmall, hqFour,
      dyadicLogScale_tendsto.eventually (eventually_sparse_core_window_geometry hκPos)] with b hb hFour hGeom
    exact hGeom (qR b) hFour hb
  obtain ⟨_, _, d, R, hR, hX, G, hG, hData, hRepresentation⟩ := finite_moment_common_path_sparse_representation
    hp hp₁ hM hMean hSecond hκPos hκ₁ qR hqOne hqSmall 1
  letI : IsProbabilityMeasure R := hR
  have hSparseR := hX.quasiMeasurePreserving.ae (hSparse qR hqPos)
  have hAt : ∀ᶠ b : ℕ in atTop, ∀ k ≤ A * qN b,
      SparseGaussianUpperAt k κ 1 (1 / 16) (1 / ((qN b : ℝ) + 1)) 8 (dyadicLogScale b) :=
    hDiagonalB.mono (fun _ hb => hb.2)
  have hRepresentation' : ∀ᵐ sample ∂ R, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (retainedSupport (dyadicSparseScale qR b) p n sample.1).card ≤ A * qN b ∧
      ∀ σ : ℝ, |σ| = 1 →
        AnalyticOnNhd ℂ (analyticRowRemainder sample.1 (G b sample) (dyadicSparseScale qR b) p n σ)
          (closedRealTube (a b) (r b + 5) (1 / 16)) ∧
        ∀ z ∈ closedRealTube (a b) (r b + 5) (1 / 16),
          ‖analyticRowRemainder sample.1 (G b sample) (dyadicSparseScale qR b) p n σ z‖ ≤
            Real.exp (-dyadicLogScale b ^ κ) := by
    filter_upwards [hRepresentation, hSparseR] with sample hRepresentation hSparseR
    filter_upwards [hRepresentation.2.2, hSparseR] with b hRep hSparseR
    intro n hn
    have hCardReal := hSparseR n hn
    dsimp only [qR] at hCardReal
    have hCard : (retainedSupport (dyadicSparseScale qR b) p n sample.1).card < A * qN b := by
      exact_mod_cast hCardReal
    refine ⟨hCard.le, ?_⟩
    intro σ hσ
    have hGeometryZ (z : ℂ) (hz : z ∈ closedRealTube (a b) (r b + 5) (1 / 16)) :
        z.re ∈ Icc (Real.log (dyadicSparseScale qR b : ℝ) / 2) (gaussianCoreRight (dyadicLogScale b)) ∧ |z.im| ≤ 1 / 4 :=
      sparse_core_tube_in_rectangle (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) z hz
    constructor
    · intro z hz
      have hzGeom := hGeometryZ z hz
      have hm : 1 ≤ dyadicSparseScale qR b := dyadicSparseScale_pos qR b
      have hLog : 0 ≤ Real.log (dyadicSparseScale qR b : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
      have hzRe : 0 ≤ z.re := (div_nonneg hLog (by norm_num)).trans hzGeom.1.1
      exact (hRepresentation.1 b n σ hσ z hzRe hzGeom.2).2
    · intro z hz
      have hzGeom := hGeometryZ z hz
      have hh := (hRep n hn).2 σ hσ z hzGeom.1 hzGeom.2
      simpa only [neg_mul, one_mul] using hh
  have hCompare := ae_actual_sparse_blocks_of_representation hp A qN a r hAt hGeometry Prod.fst hX.measurable
    G hG hData hRepresentation'
  refine ⟨q, hMono, hOne, hTop, hLoss, hDiagonal.mono (fun _ h => h.1), d, R, hR, hX, G, hG, hData, ?_⟩
  exact hCompare

end KacFiniteMomentLimitSet
