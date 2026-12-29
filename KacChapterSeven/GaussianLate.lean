import KacChapterSeven.ExceptionalSets
import KacSecondMomentLimitSet.GaussianCoreCellMassAE
import KacSecondMomentLimitSet.GaussianCoreCellComparisonAE
import KacSecondMomentLimitSet.GaussianDyadicCoreApproximationAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from GaussianCoreCellMassAE.lean. Keep the summable bound for all sufficiently late degrees. -/
open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem gaussian_core_short_cell_mass_late {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ r > 0, ∀ᶠ m : ℕ in atTop, ExceptOn gaussianCoefficientMeasure r fun g => ∀ b ≥ m, ∀ σ : Bool,
      ∀ B : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
        (B.card : ℝ) ≤ δ * dyadicLogScale b →
        (∑ i ∈ B, (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
          (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) (signedKacCoefficients (rowSign σ) g) : ℝ)) ≤ ρ * dyadicLogScale b := by
  obtain ⟨K, hK, δ, hδ, hTail⟩ := gaussian_core_short_cell_mass_tail (by norm_num : (0 : ℝ) ≤ 1) hρ (by norm_num : (0 : ℝ) < 1)
  refine ⟨δ, hδ, ?_⟩
  have hSum : Summable (fun b => 2 * K * Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left (2 * K)
  apply exceptOn_summable _ _ hSum (fun b => by positivity)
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

/- Adapted from GaussianCoreCellComparisonAE.lean. Keep the summable bound for all sufficiently late degrees. -/
open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem gaussian_core_cell_comparison_late {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η > 0, ∀ r > 0, ∀ᶠ m : ℕ in atTop, ExceptOn gaussianCoefficientMeasure r fun g => ∀ b ≥ m,
      ∀ X : ℂ → ℂ,
        (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z) →
        {u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
          (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.Finite →
        ∀ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
          (∀ i ∉ F, ∀ z ∈ closedRealTube (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
            (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) (1 / 2000),
            ‖X z - gaussianComplexSechSeries g z‖ ≤ η) →
          ∃ B : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
            (B.card : ℝ) ≤ ζ * dyadicLogScale b + F.card ∧
            |({u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
                (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ) -
              (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b))
                (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) g : ℝ)| ≤
              1 + (∑ i ∈ B, ({u | u ∈ Icc (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
                (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ)) +
                ∑ i ∈ B, (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
                  (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) g : ℝ) := by
  obtain ⟨η, hη, hCompare⟩ := gaussian_deleted_cell_interval_comparison (by norm_num : (0 : ℝ) ≤ 1)
    hζ (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2000) (by norm_num : (1 / 2000 : ℝ) ≤ 1 / 1000)
  refine ⟨η, hη, ?_⟩
  have hSum : Summable (fun b => 256 * Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left 256
  apply exceptOn_summable _ _ hSum (fun b => by positivity)
  have hLeft : Tendsto (fun b : ℕ => 3 * Real.log (dyadicLogScale b)) atTop atTop :=
    (Real.tendsto_log_atTop.comp dyadicLogScale_tendsto).const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  filter_upwards [eventually_forward_core_geometry (1 : ℕ+) (by norm_num : (0 : ℝ) ≤ 1 / 2000),
    hLeft.eventually (eventually_ge_atTop (2 : ℝ))] with b hGeometry hLeft
  obtain ⟨E, _hE, hP, hGood⟩ := hCompare (secondMomentCoreCellCount (dyadicLogScale b))
    (3 * Real.log (dyadicLogScale b)) (dyadicLogScale b) hLeft hGeometry.1
    (by simpa only [one_mul] using hGeometry.2.2.2.2)
  exact ⟨E, by simpa only [one_mul] using hP, hGood⟩

/- Adapted from GaussianDyadicCoreApproximationAE.lean. Keep the summable bound for all sufficiently late degrees. -/
open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem gaussian_forward_dyadic_core_approximation_late {ε : ℝ} (hε : 0 < ε) :
    ∀ r > 0, ∀ᶠ m : ℕ in atTop, ExceptOn gaussianCoefficientMeasure r fun g => ∀ b ≥ m,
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
  apply exceptOn_summable Good _ hSum (fun b => by positivity)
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

end KacChapterSeven
