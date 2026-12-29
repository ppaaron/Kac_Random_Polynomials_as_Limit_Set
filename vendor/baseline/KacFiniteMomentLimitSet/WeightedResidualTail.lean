import KacFiniteMomentLimitSet.FilledResidualExponential
import KacFiniteMomentLimitSet.ProductPathLaws

set_option autoImplicit false

/-! Bernstein tails for finite weighted residual rows. The iid pair law
is the actual law supplied by the shared filling construction. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem actual_weighted_residual_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B L Q u : ℝ} (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B)
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    {Z : Ω → ℕ → ℝ × ℝ}
    (hZ : MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)))
    (v : ι → ℕ) (hv : Function.Injective v) (b c : ι → ℝ)
    (hb : ∀ i, B ≤ b i) (hL : 0 < L) (hQ : 0 ≤ Q) (hu : 0 < u)
    (hBound : ∀ i, |c i| * b i ≤ L) (hSquares : ∑ i, c i ^ 2 ≤ Q) :
    R.real {ω | 2 * (Real.sqrt ((Real.exp 1 * (4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν))) * Q * u) + 4 * L * u) <
      |∑ i, c i * (filledResidual (b i) (Z ω (v i)) - ∫ z, filledResidual (b i) z ∂filledPairLaw ν B)|} ≤
        2 * Real.exp (-u) := by
  classical
  letI := filledPairLaw_probability hMass
  let V := 4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν)
  let m (i : ι) := ∫ z, filledResidual (b i) z ∂filledPairLaw ν B
  let f (i : ι) (z : ℝ × ℝ) := c i * (filledResidual (b i) z - m i)
  let X (i : ι) (ω : Ω) := f i (Z ω (v i))
  let r := 1 / (4 * L)
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact mul_nonneg (by positivity) (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg x) p))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hF (i : ι) : Measurable (f i) := ((filledResidual_measurable (b i)).sub_const (m i)).const_mul (c i)
  have hCoord (i : ι) := product_path_coordinate_preserving hZ (v i)
  have hX (i : ι) : Measurable (X i) := (hF i).comp (hCoord i).measurable
  have hIndependent : iIndepFun X R :=
    ((product_path_coordinate_independent hZ).precomp hv).comp f hF
  have hMgf : ∀ t : ℝ, |t| ≤ r → ∀ i : ι,
      Integrable (fun ω => Real.exp (t * X i ω)) R ∧
        mgf (X i) R t ≤ Real.exp (t ^ 2 * (Real.exp 1 * V * c i ^ 2)) := by
    intro t ht i
    have hScale : |t * c i| * (4 * b i) ≤ 1 := by
      rw [abs_mul]
      calc
        _ = (|t| * 4) * (|c i| * b i) := by ring
        _ ≤ (|t| * 4) * L := mul_le_mul_of_nonneg_left (hBound i) (by positivity)
        _ ≤ 1 := by
          have h := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp ht
          nlinarith only [h]
    have hOne := filledResidual_centered_local_mgf hMass hB (hb i) hp hM hScale
    have hPull := exponential_integral_pullback (hCoord i)
      (fun z => filledResidual (b i) z - m i) ((filledResidual_measurable (b i)).sub_const _)
      (t * c i) (Real.exp (Real.exp 1 * V * (t * c i) ^ 2)) hOne
    refine ⟨?_, ?_⟩
    · simpa only [X, f, mul_assoc] using hPull.1
    · convert hPull.2 using 1
      · simp only [mgf, X, f, mul_assoc]
      · congr 1
        ring
  have hSum : (∑ i, Real.exp 1 * V * c i ^ 2) ≤ Real.exp 1 * V * Q := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hSquares (mul_nonneg (Real.exp_pos _).le hV)
  have h := measureReal_abs_independent_sum_gt_le_of_local_mgf hX hIndependent Finset.univ
    (fun i => Real.exp 1 * V * c i ^ 2) hr hu (mul_nonneg (mul_nonneg (Real.exp_pos _).le hV) hQ)
    hSum (fun t ht i _ => hMgf t ht i)
  have hRecip : u / r = 4 * L * u := by dsimp only [r]; field_simp
  simpa only [X, f, m, V, hRecip] using h

end KacFiniteMomentLimitSet
