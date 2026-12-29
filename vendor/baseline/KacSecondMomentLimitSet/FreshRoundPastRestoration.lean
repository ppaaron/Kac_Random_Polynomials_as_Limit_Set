import KacSecondMomentLimitSet.FreshFieldPastDifference
import KacSecondMomentLimitSet.FiniteFieldHighLagTail
import KacSecondMomentLimitSet.QuadraticExponentialDecay
import KacSecondMomentLimitSet.AmplitudeFinitePath
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open MeasureTheory Filter Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem fresh_round_past_restoration {ξ : ℕ → ℝ} {C η ρ : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hCoeff : ∀ i : ℕ, |ξ i| ≤ C*Real.sqrt ((i : ℝ)+1)) :
    ∀ᶠ j : ℕ in atTop, ∀ n ∈ Finset.Ico (3*2^j) (4*2^j), ∀ σ : ℝ, |σ| = 1 →
      ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1/4 → z.re ≤ gaussianCoreRight (dyadicLogScale j)+ρ →
        ‖complexNormalizedSection (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n z-
          finiteIidKacField (range (n-2*2^j+1)) σ (freshReversedPath n (2*2^j) ξ) z‖ ≤ η := by
  let a : ℝ := Real.exp (-2*ρ)/4
  have ha : 0 < a := by dsimp only [a]; positivity
  have hSmall := ((quadratic_exponential_decay ha 2 (16*C)).comp dyadicLogScale_tendsto).eventually
    (eventually_le_nhds hη)
  filter_upwards [hSmall,dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with j hSmallJ hT
  intro n hn σ hσ z hx hy hRight
  let T := dyadicLogScale j
  let K : ℕ := 2^j
  let J : Finset ℕ := Finset.Ico (n-2*K+1) (n+1)
  have hn₀ : 3*K ≤ n := (mem_Ico.mp hn).1
  have hn₁ : n < 4*K := (mem_Ico.mp hn).2
  have hExp : Real.exp T = (K : ℝ) := dyadicLogScale_exp j
  have hIndex (l : ℕ) (hl : l ∈ J) : Real.exp T ≤ (l : ℝ) := by
    rw [hExp]
    exact Nat.cast_le.mpr (by have hh := mem_Ico.mp hl; omega)
  have hBound (l : ℕ) (hl : l ∈ J) : |reverseKacCoefficients n ξ l| ≤ 4*C*Real.exp T := by
    have hSqrt : Real.sqrt ((n-l : ℕ)+1 : ℝ) ≤ (n : ℝ)+1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      have hSub : ((n-l : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n l)
      nlinarith only [hSub,Nat.cast_nonneg (α := ℝ) n]
    have hnR : (n : ℝ)+1 ≤ 4*(K : ℝ) := by exact_mod_cast (by omega : n+1 ≤ 4*K)
    dsimp only [reverseKacCoefficients]
    calc
      _ ≤ C*Real.sqrt ((n-l : ℕ)+1 : ℝ) := hCoeff (n-l)
      _ ≤ C*((n : ℝ)+1) := mul_le_mul_of_nonneg_left hSqrt hC
      _ ≤ C*(4*(K : ℝ)) := mul_le_mul_of_nonneg_left hnR hC
      _ = _ := by rw [hExp]; ring
  have hCard : J.card = 2*K := by
    dsimp only [J]
    rw [Nat.card_Ico]
    omega
  rw [fresh_field_past_difference]
  have hTail := finite_field_high_lag_tail J hσ (by positivity : 0 ≤ 4*C*Real.exp T) hT hIndex hBound hx hy hRight
  have hIdentity : (J.card : ℝ)*(2*(4*C*Real.exp T))*Real.exp (-(Real.exp (-2*ρ)/4)*T^2) =
      16*C*Real.exp (2*T-a*T^2) := by
    rw [hCard,Nat.cast_mul,Nat.cast_ofNat,←hExp]
    dsimp only [a]
    calc
      _ = (16*C)*(Real.exp T*Real.exp T*Real.exp (-(Real.exp (-2*ρ)/4)*T^2)) := by ring
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 2; ring
  rw [hIdentity] at hTail
  exact hTail.trans hSmallJ

theorem second_moment_fresh_round_past_restoration {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) {η : ℝ} (hη : 0 < η) (ρ : ℝ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ j : ℕ in atTop,
      ∀ n ∈ Finset.Ico (3*2^j) (4*2^j), ∀ σ : ℝ, |σ| = 1 →
      ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1/4 → z.re ≤ gaussianCoreRight (dyadicLogScale j)+ρ →
        ‖complexNormalizedSection (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n z-
          finiteIidKacField (range (n-2*2^j+1)) σ (freshReversedPath n (2*2^j) ξ) z‖ ≤ η := by
  filter_upwards [ae_square_root_coefficient_envelope hM] with ξ hξ
  obtain ⟨C,hC,hBound⟩ := hξ
  exact fresh_round_past_restoration hC.le hη hBound

end KacSecondMomentLimitSet
