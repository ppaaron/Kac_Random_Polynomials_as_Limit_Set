import KacSecondMomentLimitSet.EndpointAnchorGrid
import KacSecondMomentLimitSet.SecondMomentBasics
import KacFiniteMomentLimitSet.LinearCoefficientJetSmallBox
import KacFiniteMomentLimitSet.FiniteMomentNonconcentration
import KacFiniteMomentLimitSet.UnitPhaseNonconcentration
import KacLimitSet2611.ReciprocalPolynomial

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory Set Finset Matrix KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Matrix

namespace KacSecondMomentLimitSet

noncomputable def endpointEvaluationCoercivity (d : ℕ) : ℝ :=
  (Real.sqrt (d : ℝ) * ((4 / (1 / (50 * (d : ℝ) ^ 2))) ^ (d - 1) / (1 / 5)))⁻¹

theorem endpointEvaluationCoercivity_pos {d : ℕ} (hd : 0 < d) : 0 < endpointEvaluationCoercivity d := by
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold endpointEvaluationCoercivity
  positivity

set_option maxHeartbeats 5000000 in
theorem second_moment_endpoint_evaluation_small_box
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ r p : ℝ, 0 < r ∧ 0 < p ∧ p < 1 ∧
      ∀ (d m n : ℕ), 2 ≤ d → 4 * d ≤ m → m ≤ n + 1 →
        ∀ a : ℝ, 0 ≤ a → a ≤ 7 / 5 → ∀ α : ℕ → ℝ, (∀ j, |α j| = 1) →
          ∀ ε > 0, ∀ center : Fin d → ℝ,
            (iidCoefficientMeasure ν).real {sample | ∀ i : Fin d,
              |kacEval (fun j => α j * sample j) n
                (endpointPowerNode (m : ℝ) (endpointAnchorOffset d a) i) - center i| ≤ ε} ≤
              Real.exp (1 / 2) *
                ((20 / (1 - Real.exp (-(1 / 4 : ℝ)))) *
                  (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) /
                    Real.sqrt (((m / (2 * d) : ℕ) : ℝ) * p)) ^ d := by
  classical
  obtain ⟨r, p, hr, hp, hpOne, hGap⟩ := exists_coefficient_interval_nonconcentration_of_integrable
    (finite_second_moment_integrable hM) hMean hSecond
  refine ⟨r, p, hr, hp, hpOne, ?_⟩
  intro d m n hd hm hn a ha haUpper α hα ε hε center
  let P := iidCoefficientMeasure ν
  let Y (j : ℕ) (sample : ℕ → ℝ) := α j * sample j
  let b := m / (2 * d)
  let q := 2 * b
  let c := endpointAnchorOffset d a
  let x := endpointPowerNode (m : ℝ) c
  let v : Fin (2 * b) × Fin d → ℕ := endpointBlockIndex
  let B (i : Fin d) (j : ℕ) := x i ^ j
  have hWidth := endpointEvenBlockWidth_budget hd hm
  have hq : 4 ≤ q := hWidth.1
  have hb : 0 < b := by dsimp only [q] at hq; omega
  have hdPos : 0 < d := zero_lt_two.trans_le hd
  have hmReal : (2 : ℝ) ≤ m := by
    have hh : 2 ≤ m := by omega
    exact_mod_cast hh
  have hBudget : (q : ℝ) * d ≤ m := by exact_mod_cast hWidth.2.1
  have hUpper : (m : ℝ) ≤ 2 * (q : ℝ) * d := by exact_mod_cast hWidth.2.2
  have hYm (j : ℕ) : Measurable (Y j) := (measurable_pi_apply j).const_mul _
  have hInd : iIndepFun Y P := (iidCoefficient_independent ν).comp (fun j y => α j * y) (fun _ => by fun_prop)
  have hYGap (j : ℕ) : ∀ z : ℝ, (P.map (Y j)).real (Icc (z - r) (z + r)) ≤ 1 - p := by
    apply interval_nonconcentration_unit_multiply (measurable_pi_apply j) (hα j)
    intro z
    rw [(iidCoefficient_hasLaw ν j).map_eq]
    exact hGap z
  have hVD (i : Fin (2 * b)) (j : Fin d) : v (i, j) ∈ range (n + 1) := by
    apply Finset.mem_range.mpr
    have hh : endpointBlockIndex (i, j) < q * d := endpointBlockIndex_lt (i, j)
    exact hh.trans_le (hWidth.2.1.trans hn)
  have hNorm (i : Fin (2 * b)) (z : Fin d → ℝ) :
      endpointEvaluationCoercivity d ^ 2 * (∑ j, z j ^ 2) ≤
        ∑ j, ((Matrix.of (fun j l : Fin d => B j (v (i, l))) *ᵥ z) j) ^ 2 := by
    have hi : i.val ≤ q := i.isLt.le
    exact endpoint_power_block_sqNorm_lower hd hmReal c
      (fun k => endpointAnchorOffset_bounds hd ha haUpper k)
      (endpointAnchorOffset_separation hd a) hBudget hUpper i.val hi z
  have hSmall := measureReal_linearCoefficientJet_box_le hb hdPos hInd hYm v
    (endpointBlockIndex_injective (2 * b) d) B (range (n + 1)) hVD
    (endpointEvaluationCoercivity_pos hdPos) hr hp hpOne.le hε hNorm hYGap center
  have hEval (sample : ℕ → ℝ) (i : Fin d) : linearCoefficientJet B (range (n + 1)) (fun j => Y j sample) i =
      kacEval (fun j => α j * sample j) n (x i) := by
    dsimp only [linearCoefficientJet, B, kacEval, Y]
    apply sum_congr rfl
    intro j _hj
    ring
  simpa only [hEval] using hSmall

end KacSecondMomentLimitSet
