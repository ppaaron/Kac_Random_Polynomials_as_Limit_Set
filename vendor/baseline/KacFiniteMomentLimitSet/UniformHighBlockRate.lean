import KacFiniteMomentLimitSet.FilteredHighBlockCircle
import KacFiniteMomentLimitSet.GrowingCapTailRate
import KacFiniteMomentLimitSet.ScaledExponentialTail
import KacFiniteMomentLimitSet.GeometricBlockWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Metric Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem uniform_filtered_high_block_circle_arbitrary_rate
    {Ω : Type*} [MeasurableSpace Ω] {A : ℝ} (hA : 0 < A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2),
      ∀ (E F D : Finset ℕ) (t R ℓ θ : ℝ) (h q u k : ℕ),
      0 < t → t ≤ 1 / 8 → 0 < R → 0 < ℓ → 1 / 2 ≤ t * ℓ →
      H ≤ (h : ℝ) → 2 * (B + 2) ≤ Real.exp ((1 / 64 : ℝ) * (h : ℝ)) → 0 < q → 2 * q ≤ h →
      0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q →
      (E.card : ℝ) / R ≤ t / 8 → θ ≤ 1 / 8 →
      Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
        t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (θ * (h : ℝ)) →
      1 ≤ t * (2 : ℝ) ^ u → t * (2 : ℝ) ^ u ≤ 2 → D ⊆ physicalDyadicBlock k →
      let p := geometricBlockWeight (Real.log 2 / 64) u k
      P.real {ω | p * Real.exp (-(1 / 128 : ℝ) * (h : ℝ)) ≤ filteredHighCircleEnvelope X E F D t h q ω} ≤
        Real.exp (-(A * (((h : ℝ) + 1 + |(k : ℝ) - (u : ℝ)|) / p))) := by
  let b := Real.log 2 / 64
  let p₀ := 1 / (8 * (1 + 2 / b))
  let M := 4 * Real.exp (Real.exp 1)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := by dsimp only [b]; positivity
  have hp : 0 < p₀ := by dsimp only [p₀]; positivity
  have hM : 1 ≤ M := by
    have h := Real.one_le_exp (Real.exp_pos (1 : ℝ)).le
    dsimp only [M]
    linarith only [h]
  obtain ⟨H, hH, hRate⟩ := uniform_geometric_block_tail_rate
    (a := 1 / 16) (c := Real.log 2 / 16) (b := b) (γ := 1 / 128) (β := 1 / 64)
    hM (by positivity) hb hp (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [b]; linarith only [hLogTwo]) hA
  refine ⟨H, hH, ?_⟩
  intro P hP X hX hInd B hB hBound hMean hSecond E F D t R ℓ θ h q u k ht htSmall hR hℓ hStep hLarge hCap hq hqh hS hSlope hθ hScale hLo hHi hD
  dsimp only
  let K := 2 * (B + 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let U := dyadicHighKernelScale (h : ℝ) u k
  have hExp := filtered_high_block_circle_exponential X hX hInd hB hBound hMean hSecond
    E F D ht htSmall hR hℓ hStep hq hqh hS hSlope hθ hScale hLo hHi hD
  have hTail := measureReal_ge_le_of_scaled_exponential
    (filteredHighCircleEnvelope X E F D t h q) (show 0 < 4 * ((B + 2) * U) by
      have hU := dyadicHighKernelScale_pos (Nat.cast_nonneg h) u k
      dsimp only [U]; positivity) hExp.1 hExp.2
    (geometricBlockWeight b u k * Real.exp (-(1 / 128 : ℝ) * (h : ℝ)))
  have hpEq : p₀ * Real.exp (-b * |(k : ℝ) - (u : ℝ)|) = geometricBlockWeight b u k := by
    dsimp only [p₀, geometricBlockWeight]
    rw [abs_sub_comm]
  have hScaleEq : (B + 2) * U = K * ((h : ℝ) + 1) * Real.exp (-(1 / 16 : ℝ) * (h : ℝ)) *
      Real.exp (-(Real.log 2 / 16) * |(k : ℝ) - (u : ℝ)|) := by
    dsimp only [U, K, dyadicHighKernelScale]
    rw [show -((h : ℝ) / 16) = -(1 / 16 : ℝ) * (h : ℝ) by ring]
    ring
  have hRate' := hRate (h : ℝ) |(k : ℝ) - (u : ℝ)| K hLarge (abs_nonneg _) hK hCap
  dsimp only at hRate'
  rw [hpEq, ← hScaleEq] at hRate'
  exact hTail.trans (by simpa only [neg_div] using hRate')

end KacFiniteMomentLimitSet
