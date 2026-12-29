import KacSecondMomentLimitSet.GaussianCoreCellMassTail
import KacSecondMomentLimitSet.ForwardCoreGeometry
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_core_short_cell_mass_ae {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ᶠ b : ℕ in atTop, ∀ σ : Bool,
      ∀ B : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
        (B.card : ℝ) ≤ δ * dyadicLogScale b →
        (∑ i ∈ B, (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
          (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) (signedKacCoefficients (rowSign σ) g) : ℝ)) ≤ ρ * dyadicLogScale b := by
  obtain ⟨K, hK, δ, hδ, hTail⟩ := gaussian_core_short_cell_mass_tail (by norm_num : (0 : ℝ) ≤ 1) hρ (by norm_num : (0 : ℝ) < 1)
  refine ⟨δ, hδ, ?_⟩
  have hSum : Summable (fun b => 2 * K * Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left (2 * K)
  apply ae_eventually_of_eventually_summable_exceptions _ _ hSum
  filter_upwards [dyadicLogScale_tendsto.eventually hTail,
    eventually_forward_core_geometry (1 : ℕ+) (by norm_num : (0 : ℝ) ≤ 1 / 2000)] with b hTail hGeometry
  let T := dyadicLogScale b
  let N := secondMomentCoreCellCount T
  let a := 3 * Real.log T
  let E (σ : Bool) : Set (ℕ → ℝ) := {g | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
    ρ * T ≤ ∑ i ∈ B, (gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) (signedKacCoefficients (rowSign σ) g) : ℝ)}
  have hEach (σ : Bool) : gaussianCoefficientMeasure.real (E σ) ≤ K * Real.exp (-T) := by
    simpa only [one_mul] using hTail N a (rowSign σ) (rowSign_abs σ)
      (by simpa only [one_mul] using hGeometry.2.2.2.2) le_rfl (by simpa only [add_zero] using hGeometry.2.2.2.1)
  refine ⟨⋃ σ : Bool, E σ, ?_, ?_⟩
  · calc
      _ ≤ ∑ σ : Bool, gaussianCoefficientMeasure.real (E σ) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _σ : Bool, K * Real.exp (-T) := sum_le_sum (fun σ _ => hEach σ)
      _ = 2 * K * Real.exp (-T) := by simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]; ring
  · intro g hg σ B hB
    exact (lt_of_not_ge (fun hBad => hg (mem_iUnion.mpr ⟨σ, B, hB, hBad⟩))).le

end KacSecondMomentLimitSet
