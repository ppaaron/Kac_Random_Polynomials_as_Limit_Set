import KacSecondMomentLimitSet.GaussianCoreApproximation
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem gaussian_forward_dyadic_core_approximation_ae {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : ℝ, |σ| = 1 →
        ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → z.re ≤ gaussianCoreRight (dyadicLogScale b) →
          ‖gaussianComplexSechSeries (signedKacCoefficients σ g) z -
            (Complex.cosh z)⁻¹ * (kacPolynomial g n).eval₂ Complex.ofRealHom ((σ : ℂ) * Complex.tanh z)‖ ≤ ε := by
  classical
  obtain ⟨C, hC, hApprox⟩ := gaussian_forward_core_fixed_precision hε (by norm_num : (0 : ℝ) < 3)
  let Good (b : ℕ) (g : ℕ → ℝ) : Prop :=
    ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : ℝ, |σ| = 1 →
      ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → z.re ≤ gaussianCoreRight (dyadicLogScale b) →
        ‖gaussianComplexSechSeries (signedKacCoefficients σ g) z -
          (Complex.cosh z)⁻¹ * (kacPolynomial g n).eval₂ Complex.ofRealHom ((σ : ℂ) * Complex.tanh z)‖ ≤ ε
  have hSum : Summable (fun b => C * Real.exp (-(2 * dyadicLogScale b))) := by
    simpa only [neg_mul] using (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 2)).mul_left C
  apply ae_eventually_of_eventually_summable_exceptions Good _ hSum
  filter_upwards [dyadicLogScale_tendsto.eventually hApprox] with b hb
  let I := Finset.Ico (2 ^ b) (2 * 2 ^ b)
  have hn (i : I) : Real.exp (dyadicLogScale b) ≤ (i.val : ℝ) := by
    rw [dyadicLogScale_exp]
    exact_mod_cast (Finset.mem_Ico.mp i.property).1
  choose E hMeas hProb hGood using fun i : I => hb i.val (hn i)
  refine ⟨⋃ i : I, E i, ?_, ?_⟩
  · calc
      _ ≤ ∑ i : I, gaussianCoefficientMeasure.real (E i) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _i : I, C * Real.exp (-(3 * dyadicLogScale b)) := sum_le_sum (fun i _ => hProb i)
      _ = C * Real.exp (-(2 * dyadicLogScale b)) := by
        have hCard : I.card = 2 ^ b := by dsimp only [I]; rw [Nat.card_Ico]; omega
        simp only [sum_const, card_univ, Fintype.card_coe, hCard, nsmul_eq_mul]
        rw [← dyadicLogScale_exp]
        calc
          _ = C * (Real.exp (dyadicLogScale b) * Real.exp (-(3 * dyadicLogScale b))) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · intro g hg n hn σ hσ z hx hy hRight
    exact hGood ⟨n, hn⟩ g (fun h => hg (mem_iUnion.mpr ⟨⟨n, hn⟩, h⟩)) σ hσ z hx hy hRight

end KacSecondMomentLimitSet
