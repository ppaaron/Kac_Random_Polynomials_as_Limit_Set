import KacChapterSeven.StageGaussianUpper
import KacSecondMomentLimitSet.SecondMomentDyadicCoreTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentDyadicCoreTail.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_dyadic_core_count_tail
    {V : ℝ} (hV : 0 < V)
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ cut p : ℝ, 0 < cut ∧ 0 < p ∧ ∀ N₀ : ℕ, ∃ δ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure rowSign cut n) ≤ p) →
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      ∀ (N : ℕ) (a : ℝ), (N : ℝ) ≤ A * dyadicLogScale b → 3 * Real.log (dyadicLogScale b) ≤ a →
        a + (N : ℝ) + 1 / 2000 ≤ gaussianCoreRight (dyadicLogScale b) →
        (iidCoefficientMeasure ν).real {ξ | (kacCriticalLevel + ε) * dyadicLogScale b ≤
          signedPolynomialWindowCount ξ n a (a + (N : ℝ))} ≤
            Real.exp (-(1 + δ) * dyadicLogScale b) := by
  classical
  obtain ⟨cut,p,hcut,hp,hP⟩ := stage_core_gaussian_upper_comparison hV rowSign rowSign_abs hA (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) < 2) (show 0 < ε / 8 by positivity)
  obtain ⟨δ₀, hδ₀, hTail⟩ := gaussian_coefficient_full_interval_exponential_tail
    (show kacCriticalLevel < kacCriticalLevel + ε / 2 by linarith only [hε])
  refine ⟨cut,p,hcut,hp,?_⟩
  intro N₀
  obtain ⟨m₀,C,hC,hComparison⟩ := hP N₀
  obtain ⟨δ, hδ, hBudget⟩ := eventually_comparison_gaussian_tail_budget hC.le hδ₀
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [dyadicLogScale_tendsto.eventually hComparison, dyadicLogScale_tendsto.eventually hTail,
    dyadicLogScale_tendsto.eventually hBudget, eventually_ge_atTop (1 : ℕ),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (Real.exp 1)),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (8 / ε))]
    with b hComparison hTail hBudget hb hTexp hTlarge
  intro ν _ hν Q hCouple hPrefix
  have ⟨hQ,hFirst,hGaussian⟩ := hCouple
  specialize hComparison ν hν Q hCouple hPrefix
  letI : IsProbabilityMeasure Q := hQ
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hXMP := geometricOriginalPath_preserving hFirst m₀
  have hGMP := geometricGaussianPath_preserving hGaussian m₀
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

end KacChapterSeven
