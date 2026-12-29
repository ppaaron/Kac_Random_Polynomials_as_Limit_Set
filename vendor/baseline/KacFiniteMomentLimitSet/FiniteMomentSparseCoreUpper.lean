import KacFiniteMomentLimitSet.FiniteMomentSparseCoreComparison
import KacFiniteMomentLimitSet.GaussianSignedBackwardCounts
import KacFiniteMomentLimitSet.GaussianDyadicArrayUpper
import KacLimitSet2611.MeasurableKacRootCounts

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def sparseCorePolynomialRootCount (q : ℝ → ℕ) (X : ℕ → ℝ) (b n : ℕ) : ℝ :=
  (realRootCount (kacPolynomial (signedKacCoefficients 1 (reverseKacCoefficients n X)) n)
    (Icc (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))
      (Real.tanh (sparseCoreRight (dyadicLogScale b)))) : ℝ) +
  (realRootCount (kacPolynomial (signedKacCoefficients (-1) (reverseKacCoefficients n X)) n)
    (Icc (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))
      (Real.tanh (sparseCoreRight (dyadicLogScale b)))) : ℝ)

theorem measurable_sparseCorePolynomialRootCount (q : ℝ → ℕ) (b n : ℕ) :
    Measurable (fun X => sparseCorePolynomialRootCount q X b n) := by
  have hCoef (σ : ℝ) : Measurable (fun X : ℕ → ℝ =>
      signedKacCoefficients σ (reverseKacCoefficients n X)) :=
    measurable_pi_lambda _ (fun j => measurable_const.mul (measurable_pi_apply (n - j)))
  have hCount (σ : ℝ) : Measurable (fun X : ℕ → ℝ =>
      (realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n X)) n)
        (Icc (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))
          (Real.tanh (sparseCoreRight (dyadicLogScale b)))) : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun j : ℕ => (j : ℝ))).comp
      ((measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc).comp (hCoef σ))
  exact (hCount 1).add (hCount (-1))

theorem measurableSet_sparseCorePolynomialRootCount_eventually_upper (q : ℝ → ℕ) (c : ℝ) :
    MeasurableSet {X : ℕ → ℝ | ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), sparseCorePolynomialRootCount q X b n ≤ c * dyadicLogScale b} := by
  have hEq : {X : ℕ → ℝ | ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), sparseCorePolynomialRootCount q X b n ≤ c * dyadicLogScale b} =
      ⋃ B : ℕ, ⋂ b : ℕ, ⋂ (_hb : B ≤ b), ⋂ n : ℕ, ⋂ (_hn : n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b)),
        {X | sparseCorePolynomialRootCount q X b n ≤ c * dyadicLogScale b} := by
    ext X
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, eventually_atTop, ge_iff_le]
  rw [hEq]
  exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun b => MeasurableSet.iInter
    (fun _ => MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ =>
      measurableSet_le (measurable_sparseCorePolynomialRootCount q b n) measurable_const)))))

set_option maxHeartbeats 1600000 in
theorem finite_moment_sparse_core_ae_upper
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p κ : ℝ}
    (hp : 2 < p) (hp₁ : p < 3) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hκ : 3 / 4 < κ) (hκ₁ : κ < 1) :
    ∃ q : ℝ → ℕ, Monotone q ∧ (∀ T, 1 ≤ q T) ∧ Tendsto q atTop atTop ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, (q T : ℝ) * T ^ κ ≤ η * T) ∧
      (∀ᶠ T : ℝ in atTop, (q T : ℝ) ≤ T ^ ((1 - κ) / 2)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᵐ X ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
        ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
          sparseCorePolynomialRootCount q X b n ≤ (kacCriticalLevel + ε) * dyadicLogScale b := by
  obtain ⟨q, hMono, hOne, hTop, hLoss, hSmall, d, R, hR, hX, G, hG, _, hComparison⟩ :=
    finite_moment_common_path_sparse_core_comparison hp hp₁ hM hMean hSecond hκ hκ₁
  letI : IsProbabilityMeasure R := hR
  refine ⟨q, hMono, hOne, hTop, hLoss, hSmall, ?_⟩
  intro ε hε
  have hκPos : 0 < κ := by linarith only [hκ]
  have hGeometry : ∀ᶠ b : ℕ in atTop,
      2 ≤ sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ) ∧
      sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ) ≤ sparseCoreRight (dyadicLogScale b) := by
    filter_upwards [dyadicLogScale_tendsto.eventually hSmall,
      (hTop.comp dyadicLogScale_tendsto).eventually (eventually_ge_atTop (4 : ℕ)),
      dyadicLogScale_tendsto.eventually (eventually_sparse_core_window_geometry hκPos)] with b hb hFour hGeom
    have hFourReal : (4 : ℝ) ≤ (q (dyadicLogScale b) : ℝ) := by exact_mod_cast hFour
    exact ⟨(hGeom _ hFourReal hb).1, (hGeom _ hFourReal hb).2.1⟩
  have hEnd : ∀ᶠ b : ℕ in atTop, sparseCoreRight (dyadicLogScale b) ≤ dyadicLogScale b / 2 := by
    filter_upwards [dyadicLogScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with b hb
    have hLog : 0 ≤ Real.log (dyadicLogScale b) := Real.log_nonneg hb
    dsimp only [sparseCoreRight, gaussianCoreRight]
    linarith only [hLog]
  have hError : ∀ᶠ b : ℕ in atTop, 2 * (1 / ((q (dyadicLogScale b) : ℝ) + 1)) ≤ ε / 2 := by
    have hSeq : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := ((hSeq.comp (hTop.comp dyadicLogScale_tendsto)).const_mul 2).eventually
      (eventually_le_nhds (show (2 : ℝ) * 0 < ε / 2 by linarith only [hε]))
    simpa only [Function.comp_apply, mul_zero] using h
  have hRef := gaussian_dyadic_array_ae_eventually_full_count_upper G hG
    (show kacCriticalLevel < kacCriticalLevel + ε / 2 by linarith only [hε])
  have hSigned := ae_all_iff.mpr (fun b => (hG b).quasiMeasurePreserving.ae
    gaussianSignedBackwardCoefficients_counts_le_full_ae)
  have hUpper : ∀ᵐ sample ∂ R, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      sparseCorePolynomialRootCount q sample.1 b n ≤ (kacCriticalLevel + ε) * dyadicLogScale b := by
    filter_upwards [hComparison, hRef, hSigned] with sample hComparison hRef hSigned
    filter_upwards [hComparison, hRef, hGeometry, hEnd, hError,
      dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with b hb hRef hGeometry hEnd hError hT
    intro n hn
    have hPos := hb n hn 1 (by norm_num)
    have hNeg := hb n hn (-1) (by norm_num)
    have hSignedCount := hSigned b n _ _ _ (by linarith only [hGeometry.1]) hGeometry.2 hEnd
    have hSignedReal := (Nat.cast_le (α := ℝ)).mpr hSignedCount
    push_cast at hSignedReal
    have hRefN := hRef n (Finset.mem_Ico.mp hn).2
    rw [neg_div] at hRefN
    have hErrorT := mul_le_mul_of_nonneg_right hError hT
    dsimp only [sparseCorePolynomialRootCount]
    linarith only [hPos, hNeg, hSignedReal, hRefN, hErrorT]
  have hPush := (ae_map_iff hX.measurable.aemeasurable
    (measurableSet_sparseCorePolynomialRootCount_eventually_upper q (kacCriticalLevel + ε))).mpr hUpper
  rwa [hX.map_eq] at hPush

end KacFiniteMomentLimitSet
