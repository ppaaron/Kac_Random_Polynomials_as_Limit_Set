import KacFiniteMomentLimitSet.SplicedSectionBlockError
import KacFiniteMomentLimitSet.FullSectionRootComparison
import KacFiniteMomentLimitSet.GaussianArrayPerturbationAE
import KacFiniteMomentLimitSet.DyadicCoefficientEnvelope
import KacFiniteMomentLimitSet.IndependentBlockCopies
import KacFiniteMomentLimitSet.ReversedRootPartition
import KacFiniteMomentLimitSet.GaussianCoreStatistic
import KacFiniteMomentLimitSet.DyadicBlockLifting
import KacFiniteMomentLimitSet.CoreHitEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3200000 in
theorem ae_selected_spliced_core_count_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (X : ℕ → Ω → ℕ → ℝ) (hX : ∀ b, MeasurePreserving (X b) P (iidCoefficientMeasure ν))
    (Y : Ω → ℕ → ℝ) (hY : MeasurePreserving Y P (iidCoefficientMeasure ν))
    (G : ℕ → Ω → ℤ → ℝ) (hG : ∀ b, MeasurePreserving (G b) P gaussianBilateralMeasure)
    (q : ℝ → ℕ) (r : ℕ)
    (hGeometry : ∀ᶠ b : ℕ in atTop,
      2 ≤ sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ) ∧
      sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ) ≤ sparseCoreRight (dyadicLogScale b) ∧
      sparseCoreRight (dyadicLogScale b) - sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ) ≤ dyadicLogScale b)
    (hAgree : ∀ j : ℕ, ∀ ω : Ω, ∀ i ∈ Finset.Ico (2 ^ (parityDyadicBlock r j - 1))
      (2 * 2 ^ parityDyadicBlock r j), Y ω i = X (parityDyadicBlock r j) ω i)
    (select : (b : ℕ) → (ℤ → ℝ) → Fin (2 ^ b))
    (hNo : ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop,
      ¬(retainedSupport (sparseBlockScale (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)) p
        (2 ^ b + (select b (G b ω)).val) (X b ω)).Nonempty)
    (hRep : ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop,
      ∀ σ : ℝ, |σ| = 1 → ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ z : ℂ,
      z.re ∈ Icc (Real.log (sparseBlockScale (dyadicLogScale b) (q (dyadicLogScale b) : ℝ) : ℝ) / 2)
        (gaussianCoreRight (dyadicLogScale b)) → |z.im| ≤ 1 / 4 →
      ‖smallReversedComplexSection (X b ω) (sparseBlockScale (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)) p n σ z -
        complexGaussianDegreeRaw n (G b ω) σ z‖ ≤ Real.exp (-2 * dyadicLogScale b ^ (7 / 8 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      let b := parityDyadicBlock r j
      let n := 2 ^ b + (select b (G b ω)).val
      |reversedSignedRootCount (Y ω) n
          (Icc (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))
            (Real.tanh (sparseCoreRight (dyadicLogScale b)))) -
        gaussianSignedCoreCount (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
          (sparseCoreRight (dyadicLogScale b)) n (G b ω)| ≤ ε * dyadicLogScale b := by
  let a (b : ℕ) := sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)
  let u (b : ℕ) := sparseCoreRight (dyadicLogScale b)
  have hCompare := gaussian_array_small_analytic_ae G hG a u hGeometry
    (by norm_num : (3 / 4 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 16) (half_pos hε)
  have hBoundX := ae_dyadic_coefficient_array_envelope hp hM X hX
  have hBoundY := ae_dyadic_coefficient_array_envelope hp hM (fun _ => Y) (fun _ => hY)
  have hAnalytic := ae_all_iff.mpr (fun b => (hG b).quasiMeasurePreserving.ae complexGaussianDegreeRaw_analytic_ae)
  have hRawReal := ae_all_iff.mpr (fun b => (hG b).quasiMeasurePreserving.ae complexGaussianDegreeRaw_real_agreement_ae)
  have hRegReal := ae_all_iff.mpr (fun b => (hG b).quasiMeasurePreserving.ae gaussianSignedBackwardCoefficients_real_process_ae)
  have hNZ := hY.quasiMeasurePreserving.ae (ae_iidCoefficient_exists_ne_zero_of_secondMoment hSecond)
  filter_upwards [hCompare, hBoundX, hBoundY, hAnalytic, hRawReal, hRegReal, hNZ, hNo, hRep]
    with ω hCompare hBX hBY hAnalytic hRawReal hRegReal hNZ hNo hRep
  obtain ⟨j₀, hj₀⟩ := hNZ
  have hDegrees := eventually_on_dyadic_blocks (eventually_ge_atTop j₀)
  have hTop := parityDyadicBlock_tendsto r
  filter_upwards [hTop.eventually hCompare, hTop.eventually hBX, hTop.eventually hBY,
    hTop.eventually hNo, hTop.eventually hRep, hTop.eventually hDegrees,
    hTop.eventually (eventually_ge_atTop (1 : ℕ)),
    hTop.eventually (dyadicLogScale_tendsto.eventually
      (eventually_prefix_restoration_tolerance (by norm_num : (7 / 8 : ℝ) < 1) 2)),
    hTop.eventually (dyadicLogScale_tendsto.eventually
      (eventually_two_small_exponential_errors (by norm_num : (0 : ℝ) < 7 / 8)))]
    with j hCompare hBX hBY hNo hRep hDegrees hb hRestore hTwo
  let b := parityDyadicBlock r j
  let n := 2 ^ b + (select b (G b ω)).val
  have hn : n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b) := selected_degree_mem_dyadic_block b _
  have hFull := spliced_selected_block_section_error (X b ω) (Y ω) (G b ω) hb hn hNo
    (hAgree j ω) hBX hBY (fun σ hσ z hz hy => hRep σ hσ n hn z hz hy) hRestore hTwo
  have hStrip : ∀ z ∈ closedRealTube (a b) (u b) (1 / 16), 0 ≤ z.re ∧ |z.im| ≤ 1 / 4 := by
    intro z hz
    have hRect := sparse_core_tube_in_rectangle (T := dyadicLogScale b) (q := (q (dyadicLogScale b) : ℝ))
      (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) z
      (by obtain ⟨v, hv, hzv⟩ := hz; exact ⟨v, ⟨hv.1, by dsimp only [u] at hv; linarith only [hv.2]⟩, hzv⟩)
    exact ⟨(div_nonneg (Real.log_natCast_nonneg _) (by norm_num)).trans hRect.1.1, hRect.2⟩
  have hPiece (σ : ℝ) (hσ : |σ| = 1) :
      |(realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (Y ω))) n)
        (Icc (Real.tanh (a b)) (Real.tanh (u b))) : ℝ) -
        (gaussianIntervalZeroCount (a b) (u b) (gaussianSignedBackwardCoefficients n σ (G b ω)) : ℝ)| ≤
          (ε / 2) * dyadicLogScale b := by
    have hσne : σ ≠ 0 := by intro hz; rw [hz, abs_zero] at hσ; norm_num at hσ
    apply polynomial_count_close_of_full_section_error (Y ω) (G b ω) n σ (a b) (u b)
      (1 / 16) 1 (7 / 8) (ε / 2) (dyadicLogScale b)
      (kacPolynomial_signedReverse_ne_zero (hDegrees n hn) hj₀ hσne) hStrip
    · intro z hz
      have hGeom := hStrip z hz
      exact hAnalytic b n σ hσ z hGeom.1 hGeom.2
    · intro v
      calc
        _ = (gaussianDegreeProcess n (σ * v) (G b ω) : ℂ) := hRawReal b n σ hσ v
        _ = _ := congrArg Complex.ofReal (hRegReal b n σ hσ v).symm
    · intro z hz
      simpa only [neg_mul, one_mul] using hFull σ hσ z hz
    · exact hCompare n (Finset.mem_Ico.mp hn).2 σ hσ
  have hPos := hPiece 1 (by norm_num)
  have hNeg := hPiece (-1) (by norm_num)
  simp only [signedKacCoefficients_one_eq, signedKacCoefficients_neg_one_eq] at hPos hNeg
  dsimp only [reversedSignedRootCount, gaussianSignedCoreCount]
  have hP := abs_le.mp hPos
  have hN := abs_le.mp hNeg
  exact abs_le.mpr ⟨by linarith only [hP.1, hN.1], by linarith only [hP.2, hN.2]⟩

end KacFiniteMomentLimitSet
