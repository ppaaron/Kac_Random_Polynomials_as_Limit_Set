import KacSecondMomentLimitSet.SecondMomentCoreGaussianUpper
import KacSecondMomentLimitSet.SignedCoreTailTransfer
import KacFiniteMomentLimitSet.DyadicAnalyticScales
import KacFiniteMomentLimitSet.SignedRowProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem eventually_comparison_gaussian_tail_budget {C δ₀ : ℝ} (hC : 0 ≤ C) (hδ₀ : 0 < δ₀) :
    ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
      2 * C * Real.exp (-(2 * T)) + Real.exp (-(1 + δ₀) * T) ≤ Real.exp (-(1 + δ) * T) := by
  let r := min 1 δ₀
  have hr : 0 < r := lt_min zero_lt_one hδ₀
  have hPref := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hr))).eventually
    (eventually_ge_atTop (2 * C + 1))
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hPref, eventually_ge_atTop (0 : ℝ)] with T hPref hT
  have h₁ : Real.exp (-(2 * T)) ≤ Real.exp (-(1 + r) * T) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_left 1 δ₀) hT
    dsimp only [r]
    linarith only [hh]
  have h₂ : Real.exp (-(1 + δ₀) * T) ≤ Real.exp (-(1 + r) * T) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_right 1 δ₀) hT
    dsimp only [r]
    linarith only [hh]
  calc
    _ ≤ (2 * C + 1) * Real.exp (-(1 + r) * T) := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * C)) h₂
      nlinarith only [hh]
    _ ≤ Real.exp ((r / 2) * T) * Real.exp (-(1 + r) * T) :=
      mul_le_mul_of_nonneg_right hPref (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 7000000 in
theorem second_moment_dyadic_core_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      ∀ (N : ℕ) (a : ℝ), (N : ℝ) ≤ A * dyadicLogScale b → 3 * Real.log (dyadicLogScale b) ≤ a →
        a + (N : ℝ) + 1 / 2000 ≤ gaussianCoreRight (dyadicLogScale b) →
        (iidCoefficientMeasure ν).real {ξ | (kacCriticalLevel + ε) * dyadicLogScale b ≤
          signedPolynomialWindowCount ξ n a (a + (N : ℝ))} ≤
            Real.exp (-(1 + δ) * dyadicLogScale b) := by
  classical
  obtain ⟨m₀, Q, hQ, hFirst, hGaussian, C, hC, hComparison⟩ := second_moment_core_gaussian_upper_comparison
    hM hMean hSecond rowSign rowSign_abs hA (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) < 2) (show 0 < ε / 8 by positivity)
  letI : IsProbabilityMeasure Q := hQ
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hXMP := geometricOriginalPath_preserving hFirst m₀
  have hGMP := geometricGaussianPath_preserving hGaussian m₀
  obtain ⟨δ₀, hδ₀, hTail⟩ := gaussian_coefficient_full_interval_exponential_tail
    (show kacCriticalLevel < kacCriticalLevel + ε / 2 by linarith only [hε])
  obtain ⟨δ, hδ, hBudget⟩ := eventually_comparison_gaussian_tail_budget hC.le hδ₀
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [dyadicLogScale_tendsto.eventually hComparison, dyadicLogScale_tendsto.eventually hTail,
    dyadicLogScale_tendsto.eventually hBudget, eventually_ge_atTop (1 : ℕ),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (Real.exp 1)),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (8 / ε))]
    with b hComparison hTail hBudget hb hTexp hTlarge
  intro n hn N a hN ha hRight
  let T := dyadicLogScale b
  have hTOne : 1 ≤ T := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hTexp
  have hT : 0 ≤ T := zero_le_one.trans hTOne
  have hLog : 1 ≤ Real.log T := by
    have hh := Real.log_le_log (Real.exp_pos (1 : ℝ)) hTexp
    rwa [Real.log_exp] at hh
  have hnLower : Real.exp T ≤ (n : ℝ) := by
    rw [dyadicLogScale_exp]
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hnUpper : n + 1 ≤ 2 * 2 ^ b := (Finset.mem_Ico.mp hn).2
  have hK : ((b + 2 : ℕ) : ℝ) ≤ 10 * T := by
    dsimp only [T]
    rw [dyadicLogScale_eq]
    push_cast
    have hbReal : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hLogBound : (3 : ℝ) ≤ 10 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hh := mul_le_mul_of_nonneg_right hLogBound (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    nlinarith only [hh, hbReal]
  have hEnd : n + 1 ≤ growingBlockStart (geometricBlockLength m₀) (b + 2) := by
    rw [show b + 2 = (b + 1) + 1 by omega, geometricBlockStart_succ]
    apply hnUpper.trans
    calc
      _ = 2 ^ (b + 1) := by rw [pow_succ]; ring
      _ ≤ (m₀ : ℕ) * 2 ^ (b + 1) := Nat.le_mul_of_pos_left _ m₀.pos
  have hab : a ≤ a + (N : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have haPos : 0 < a := by linarith only [ha, hLog]
  have hFullRight : a + (N : ℝ) ≤ T / 2 := by
    have hh := Real.log_nonneg hTOne
    change a + (N : ℝ) + 1 / 2000 ≤ T / 2 - Real.log T at hRight
    linarith only [hRight, hh]
  have hThreshold : (kacCriticalLevel + ε / 2) * T + 2 * ((ε / 8) * T + 1) ≤ (kacCriticalLevel + ε) * T := by
    have hh := (div_le_iff₀ hε).mp hTlarge
    nlinarith only [hh]
  obtain ⟨Epos, _hEpos, hPpos, hPos⟩ := hComparison (b + 2) n N a false hT hK hnLower hEnd hN ha hRight
  obtain ⟨Eneg, _hEneg, hPneg, hNeg⟩ := hComparison (b + 2) n N a true hT hK hnLower hEnd hN ha hRight
  have hProbability := signed_core_comparison_probability (geometricOriginalPath m₀) (geometricGaussianPath m₀)
    hXMP hGMP n haPos hab hFullRight hThreshold Epos Eneg
    (fun sample hs => by simpa only [rowSign, Bool.false_eq_true, if_false, add_assoc] using hPos sample hs)
    (fun sample hs => by simpa only [rowSign, if_true, add_assoc] using hNeg sample hs)
  apply hProbability.trans
  have hh := add_le_add (add_le_add hPpos hPneg) hTail
  have hEq : C * Real.exp (-(2 * T)) + C * Real.exp (-(2 * T)) + Real.exp (-(1 + δ₀) * T) =
      2 * C * Real.exp (-(2 * T)) + Real.exp (-(1 + δ₀) * T) := by ring
  simpa only [T, neg_div] using (hh.trans_eq hEq).trans hBudget

end KacSecondMomentLimitSet
