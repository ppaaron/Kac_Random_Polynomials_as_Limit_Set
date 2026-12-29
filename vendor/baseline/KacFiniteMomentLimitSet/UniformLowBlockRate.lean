import KacFiniteMomentLimitSet.FilteredLowDyadicUpperTail
import KacFiniteMomentLimitSet.RealCoefficientBlockExponential
import KacFiniteMomentLimitSet.GrowingCapTailRate
import KacFiniteMomentLimitSet.ScaledExponentialTail
import KacFiniteMomentLimitSet.GeometricBlockWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem uniform_filtered_low_upper_block_arbitrary_rate
    {Ω : Type*} [MeasurableSpace Ω] {A : ℝ} (hA : 0 < A) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2),
      ∀ (E F D : Finset ℕ) (t R ℓ H : ℝ) (q u k : ℕ) (c : ℕ → ℝ),
      0 < t → t ≤ 1 → 0 < R → 0 < ℓ → 1 / 2 ≤ t * ℓ → H₀ ≤ H → B + 2 ≤ Real.exp ((1 / 64 : ℝ) * H) →
      2 * (q : ℝ) ≤ H → 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q →
      (E.card : ℝ) / R ≤ t / 8 →
      Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
        t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (H / 8) →
      1 ≤ t * (2 : ℝ) ^ u → D ⊆ physicalDyadicBlock k →
      (∀ i ∈ D, 16 * (2 : ℝ) ^ u * H ≤ (i : ℝ)) →
      (∀ i ∈ D, |c i| ≤ |filteredNormalizedDerivativeWeight E F t q i|) →
      let p := geometricBlockWeight (1 / 256) u k
      P.real {ω | p * Real.exp (-(1 / 512 : ℝ) * H) ≤ |∑ i ∈ D, c i * X i ω|} ≤
        Real.exp (-(A * ((H + 1 + |(k : ℝ) - (u : ℝ)|) / p))) := by
  let b : ℝ := 1 / 256
  let p₀ := 1 / (8 * (1 + 2 / b))
  let M := 2 * Real.exp (Real.exp 1)
  have hp : 0 < p₀ := by dsimp only [p₀, b]; positivity
  have hM : 1 ≤ M := by
    have h := Real.one_le_exp (Real.exp_pos (1 : ℝ)).le
    dsimp only [M]
    linarith only [h]
  obtain ⟨H₀, hH₀, hRate⟩ := uniform_geometric_block_tail_rate
    (a := 1) (c := 1 / 16) (b := b) (γ := 1 / 512) (β := 1 / 64)
    hM (by norm_num) (by dsimp only [b]; norm_num) hp
    (by norm_num) (by norm_num) (by norm_num) (by dsimp only [b]; norm_num) hA
  refine ⟨H₀, hH₀, ?_⟩
  intro P hP X hX hInd B hB hBound hMean hSecond E F D t R ℓ H q u k c ht htOne hR hℓ hStep hLarge hCap hOrder hS hSlope hScale hLo hD hUpper hDom
  dsimp only
  have hH : 1 ≤ H := hH₀.trans hLarge
  let K := B + 2
  have hK : 0 < K := by dsimp only [K]; positivity
  let U := (H + 1) * (4 * Real.exp (-H) * Real.exp (-|(k : ℝ) - (u : ℝ)| / 16))
  have hU : 0 < U := by dsimp only [U]; positivity
  have hKernel : ∀ i ∈ D, Real.sqrt ((i : ℝ) + 1) * |c i| ≤ U := by
    intro i hi
    have hLow := filtered_low_upper_block_radius E F D ht htOne hR hℓ hStep hH hOrder hS hSlope hScale hLo hD hUpper i hi
    have hNorm := mul_le_mul_of_nonneg_left (hDom i hi) (Real.sqrt_nonneg ((i : ℝ) + 1))
    apply (hNorm.trans hLow).trans
    have hBase : 0 ≤ 4 * Real.exp (-H) * Real.exp (-|(k : ℝ) - (u : ℝ)| / 16) := by positivity
    dsimp only [U]
    have hFactor : 1 ≤ H + 1 := by linarith only [hH]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hFactor hBase
  have hExp := independent_real_coefficient_block_exponential X hX hInd hB hBound hMean hSecond D hD c hU hKernel
  have hTail := measureReal_ge_le_of_scaled_exponential (fun ω => |∑ i ∈ D, c i * X i ω|)
    (show 0 < (B + 2) * U by positivity) hExp.1 hExp.2
    (geometricBlockWeight b u k * Real.exp (-(1 / 512 : ℝ) * H))
  have hpEq : p₀ * Real.exp (-b * |(k : ℝ) - (u : ℝ)|) = geometricBlockWeight b u k := by
    dsimp only [p₀, geometricBlockWeight]
    rw [abs_sub_comm]
  have hScaleEq : (B + 2) * U = 4 * (K * (H + 1) * Real.exp (-(1 : ℝ) * H) *
      Real.exp (-(1 / 16 : ℝ) * |(k : ℝ) - (u : ℝ)|)) := by
    dsimp only [U, K]
    rw [show -|(k : ℝ) - (u : ℝ)| / 16 = -(1 / 16 : ℝ) * |(k : ℝ) - (u : ℝ)| by ring]
    simp only [neg_one_mul]
    ring
  have hRate' := hRate H |(k : ℝ) - (u : ℝ)| K hLarge (abs_nonneg _) hK hCap
  dsimp only at hRate'
  rw [hpEq, ← hScaleEq] at hRate'
  exact hTail.trans (by simpa only [neg_div] using hRate')

end KacFiniteMomentLimitSet
