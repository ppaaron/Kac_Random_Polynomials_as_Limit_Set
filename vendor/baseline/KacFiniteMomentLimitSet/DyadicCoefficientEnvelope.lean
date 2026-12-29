import KacFiniteMomentLimitSet.SparseOutliers
import KacFiniteMomentLimitSet.DyadicAnalyticScales
import KacFiniteMomentLimitSet.CommonPathCouplings
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem finite_coefficient_envelope_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p T : ℝ} (hp : 0 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (N : ℕ) :
    (iidCoefficientMeasure ν).real {ξ | ∃ i < N, Real.exp (2 * T) < |ξ i|} ≤
      (N : ℝ) * (∫ x : ℝ, |x| ^ p ∂ν) * Real.exp (-(2 * p * T)) := by
  classical
  let E (i : Fin N) : Set (ℕ → ℝ) := {ξ | Real.exp (2 * T) < |ξ i.val|}
  have hEq : {ξ : ℕ → ℝ | ∃ i < N, Real.exp (2 * T) < |ξ i|} = ⋃ i : Fin N, E i := by
    ext ξ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨i, hi, hξ⟩ => ⟨⟨i, hi⟩, hξ⟩, fun ⟨i, hξ⟩ => ⟨i, i.isLt, hξ⟩⟩
  have hEach (i : Fin N) : (iidCoefficientMeasure ν).real (E i) ≤
      (∫ x : ℝ, |x| ^ p ∂ν) * Real.exp (-(2 * p * T)) := by
    have hLaw : MeasurePreserving (fun ξ : ℕ → ℝ => ξ i.val) (iidCoefficientMeasure ν) ν :=
      measurePreserving_eval_infinitePi _ i.val
    have h := (measureReal_preimage_le_of_preserving hLaw {x : ℝ | Real.exp (2 * T) < |x|}).trans
      (measure_abs_gt_le_power_moment hp (Real.exp_pos _) hM)
    refine h.trans_eq ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hEq]
  refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum (fun i _ => hEach i)).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem ae_dyadic_coefficient_array_envelope
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (X : ℕ → Ω → ℕ → ℝ)
    (hX : ∀ b, MeasurePreserving (X b) P (iidCoefficientMeasure ν)) :
    ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop, ∀ i < 2 * 2 ^ b,
      |X b ω i| ≤ Real.exp (2 * dyadicLogScale b) := by
  let M := ∫ x : ℝ, |x| ^ p ∂ν
  let Q (b : ℕ) (ω : Ω) := ∀ i < 2 * 2 ^ b, |X b ω i| ≤ Real.exp (2 * dyadicLogScale b)
  apply ae_eventually_of_eventually_summable_exceptions Q (fun b => 2 * M * Real.exp (-((2 * p - 1) * dyadicLogScale b)))
  · simpa only [neg_mul] using
      (summable_dyadicLogScale_exp (by linarith only [hp] : 0 < 2 * p - 1)).mul_left (2 * M)
  · apply Filter.Eventually.of_forall
    intro b
    let B : Set (ℕ → ℝ) := {ξ | ∃ i < 2 * 2 ^ b, Real.exp (2 * dyadicLogScale b) < |ξ i|}
    refine ⟨X b ⁻¹' B, ?_, ?_⟩
    · refine (measureReal_preimage_le_of_preserving (hX b) B).trans
        ((finite_coefficient_envelope_tail (by linarith only [hp] : 0 < p) hM (2 * 2 ^ b)).trans_eq ?_)
      rw [Nat.cast_mul, Nat.cast_ofNat, ← dyadicLogScale_exp]
      dsimp only [M]
      calc
        _ = 2 * (∫ x : ℝ, |x| ^ p ∂ν) *
            (Real.exp (dyadicLogScale b) * Real.exp (-(2 * p * dyadicLogScale b))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · intro ω hω i hi
      exact le_of_not_gt (fun h => hω ⟨i, hi, h⟩)

end KacFiniteMomentLimitSet
