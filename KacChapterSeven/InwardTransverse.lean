import KacChapterSeven.InwardGrid
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacChapterSeven.StageFamily

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem summable_square_shift (C : ℝ) :
    Summable (fun K : ℕ => C / ((K:ℝ)+1)^2) := by
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left C
  simpa only [Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one] using hs

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem ae_coefficient_envelope (hi : Integrable (fun x : ℝ => x) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ K : ℕ in atTop,
      ∀ i ≤ 2*K, |ξ i| ≤ ((K:ℝ)+1)^3 := by
  let C := ∫ x : ℝ, |x| ∂ν
  have hC : 0 ≤ C := integral_nonneg (fun _ => abs_nonneg _)
  apply ae_eventually_of_eventually_summable_exceptions _ _ (summable_square_shift (2*C))
  filter_upwards with K
  let E (j : Fin (2*K+1)) := {ξ : Path | ((K:ℝ)+1)^3 < |ξ j.val|}
  have he (j : Fin (2*K+1)) : (iidCoefficientMeasure ν).real (E j) ≤ C / ((K:ℝ)+1)^3 := by
    have h := measure_abs_gt_le_power_moment (ν := ν) (by norm_num : (0:ℝ)<1)
      (show 0 < ((K:ℝ)+1)^3 by positivity) (by simpa only [Real.rpow_one] using hi.abs)
    rw [measureReal_def, show E j = Function.eval j.val ⁻¹' {x : ℝ | ((K:ℝ)+1)^3 < |x|} by rfl,
      iidCoefficientMeasure,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j.val).measure_preimage
        (s := {x : ℝ | ((K:ℝ)+1)^3 < |x|})
        (measurableSet_lt measurable_const measurable_id.abs).nullMeasurableSet]
    simpa only [Real.rpow_one,C,measureReal_def] using h
  refine ⟨⋃ j, E j, ?_,?_⟩
  · apply (measureReal_iUnion_fintype_le E).trans
    apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    linarith only [hC]
  · intro ξ hξ i hi'
    exact le_of_not_gt fun h => hξ (mem_iUnion.mpr ⟨⟨i,by omega⟩,h⟩)

theorem ae_grid_clear (hv : IntervalDensity ν) (a : ℝ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ K : ℕ in atTop, ξ ∉ gridEvent a K := by
  apply ae_eventually_of_eventually_summable_exceptions _ _ (summable_square_shift 18)
  exact Eventually.of_forall fun K => ⟨gridEvent a K,grid_probability hv a K,fun _ => id⟩

theorem ae_level_clear (hv : IntervalDensity ν) (a : ℕ → ℝ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ K : ℕ in atTop,
      jetTolerance K < |kacEval ξ K (a K)| := by
  apply ae_eventually_of_eventually_summable_exceptions _ _ (summable_square_shift 2)
  filter_upwards with K
  refine ⟨{ξ | |kacEval ξ K (a K)| ≤ jetTolerance K},?_,fun _ h => lt_of_not_ge h⟩
  refine (evaluation_small hv K _ (jetTolerance_pos _).le).trans ?_
  rw [jetTolerance,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by simp) (by norm_num))

theorem ae_transverse (hv : IntervalDensity ν) (hi : Integrable (fun x : ℝ => x) ν)
    (a b : ℕ → ℝ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ K : ℕ in atTop,
      (∀ i ≤ 2*K, |ξ i| ≤ ((K:ℝ)+1)^3) ∧
      jetTolerance K < |kacEval ξ K (a K)| ∧ jetTolerance K < |kacEval ξ K (b K)| ∧
      ∀ x : ℝ, |x| ≤ 1 → |kacEval ξ K x| ≤ jetTolerance K →
        jetTolerance K ≤ |deriv (kacEval ξ K) x| := by
  filter_upwards [ae_grid_clear hv (-1),ae_grid_clear hv 0,ae_level_clear hv a,
    ae_level_clear hv b,ae_coefficient_envelope hi] with ξ hl hr ha hb hc
  filter_upwards [hl,hr,ha,hb,hc] with K hl hr ha hb hc
  exact ⟨hc,ha,hb,fun _ => avoids_small_jet (fun i hi => hc i (by omega)) hl hr⟩

end KacChapterSeven
