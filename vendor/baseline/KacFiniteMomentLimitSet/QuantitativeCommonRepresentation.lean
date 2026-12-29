import KacFiniteMomentLimitSet.BlockAnalyticComparison
import KacFiniteMomentLimitSet.CommonSignedMomentCoupling
import KacFiniteMomentLimitSet.DyadicAnalyticScales
import KacLimitSet2611.ChernoffUpper

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem finite_moment_common_path_quantitative_representation
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p κ : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (q : ℕ → ℝ) (hq : ∀ b, 1 ≤ q b)
    (hqSmall : ∀ᶠ b : ℕ in atTop, q b ≤ dyadicLogScale b ^ ((1 - κ) / 2)) (D : ℝ) :
    ∃ d : ℕ → ℕ, ∃ R : Measure (CommonSignedFiniteMomentSpace d), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R (iidCoefficientMeasure ν) ∧
      ∃ G : ℕ → CommonSignedFiniteMomentSpace d → ℤ → ℝ,
        (∀ b, MeasurePreserving (G b) R gaussianBilateralMeasure) ∧
        (∀ᶠ b : ℕ in atTop, IndepFun
          (fun ω : CommonSignedFiniteMomentSpace d => fun i =>
            revealedCoefficient ((dyadicSparseScale q b : ℝ) ^ (2 / (p + 2))) (ω.1 i)) (G b) R) ∧
        ∀ᶠ b : ℕ in atTop,
          R.real (blockAnalyticComparisonBadEvent p κ D (dyadicLogScale b) (q b) Prod.fst (G b)) ≤
            Real.exp (-2 * dyadicLogScale b) := by
  classical
  obtain ⟨B₀, A, hB₀, hA, hCommon⟩ := finite_moment_common_path_signed_coupling hp hp₁ hM hMean hSecond
  have hAdmissible : ∀ᶠ b : ℕ in atTop,
      B₀ ≤ (dyadicSparseScale q b : ℝ) ^ (2 / (p + 2)) ∧
      4 * (dyadicSparseScale q b : ℝ) ^ (2 / (p + 2)) ≤ Real.sqrt (momentCouplingLength (dyadicSparseScale q b) p : ℝ) := by
    filter_upwards [dyadicLogScale_tendsto.eventually (sparseBlockScale_uniform_coupling_admissible hp hκ B₀), hqSmall]
      with b hb hSmall
    exact hb (q b) (zero_lt_one.trans_le (hq b)) hSmall
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hAdmissible
  let d₀ : ℕ := ⌈(4 * B₀) ^ 2⌉₊ + 1
  have hd₀ : 0 < d₀ := Nat.succ_pos _
  have hSize₀ : 4 * B₀ ≤ Real.sqrt (d₀ : ℝ) := by
    apply (Real.le_sqrt (by linarith only [hB₀]) (Nat.cast_nonneg d₀)).mpr
    have h := Nat.le_ceil ((4 * B₀) ^ 2)
    dsimp only [d₀]
    push_cast
    linarith only [h]
  let B (b : ℕ) : ℝ := if b₀ ≤ b then (dyadicSparseScale q b : ℝ) ^ (2 / (p + 2)) else B₀
  let d (b : ℕ) : ℕ := if b₀ ≤ b then momentCouplingLength (dyadicSparseScale q b) p else d₀
  have hB (b : ℕ) : B₀ ≤ B b := by
    dsimp only [B]
    split_ifs with hb
    · exact (hb₀ b hb).1
    · exact le_rfl
  have hd (b : ℕ) : 0 < d b := by
    dsimp only [d]
    split_ifs with hb
    · exact momentCouplingLength_pos (dyadicSparseScale_pos q b) p
    · exact hd₀
  have hSize (b : ℕ) : 4 * B b ≤ Real.sqrt (d b : ℝ) := by
    dsimp only [B, d]
    split_ifs with hb
    · exact (hb₀ b hb).2
    · exact hSize₀
  obtain ⟨R, hR, hX, η, G, hScales⟩ := hCommon B d hB hd hSize
  letI : IsProbabilityMeasure R := hR
  have hG (b : ℕ) : MeasurePreserving (G b) R gaussianBilateralMeasure := (hScales b).2.1
  refine ⟨d, R, hR, hX, G, hG, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop b₀] with b hb
    simpa only [B, if_pos hb] using (hScales b).2.2.1
  · let E (b : ℕ) := blockAnalyticComparisonBadEvent p κ D (dyadicLogScale b) (q b) Prod.fst (G b)
    have hProb : ∀ᶠ b : ℕ in atTop, R.real (E b) ≤ Real.exp (-2 * dyadicLogScale b) := by
      have hCompare := dyadicLogScale_tendsto.eventually
        (eventually_block_analytic_comparison_tail (Ω := CommonSignedFiniteMomentSpace d) hp hp₁ hM hMean hSecond
          hκ hκ₁ hA.le (by norm_num : (0 : ℝ) ≤ 2) D)
      filter_upwards [hCompare, hqSmall, eventually_ge_atTop b₀,
        dyadicLogScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with b hb hSmall hLarge hT
      have hBeq : B b = (dyadicSparseScale q b : ℝ) ^ (2 / (p + 2)) := if_pos hLarge
      have hDeq : d b = momentCouplingLength (dyadicSparseScale q b) p := if_pos hLarge
      have hPair := (hScales b).2.2.2.1
      rw [hBeq] at hPair
      apply hb (q b) (hq b) hSmall R hR Prod.fst (η b) (G b) (hG b) hPair
      have hU : 0 < (2 + 8 : ℝ) * dyadicLogScale b := by linarith only [hT]
      have hTail := (hScales b).2.2.2.2 (analyticBlockSize (dyadicLogScale b))
        ((2 + 8) * dyadicLogScale b) (Real.log (dyadicSparseScale q b : ℝ) / 2) hU
      rw [hBeq, hDeq] at hTail
      simpa only [signedCouplingBadEvent, complexNormalizedSection] using hTail
    exact hProb

end KacFiniteMomentLimitSet
