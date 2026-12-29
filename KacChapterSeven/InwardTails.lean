import KacChapterSeven.InwardChernoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem ae_count_upper {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (F : Path → ℕ → ℝ) {u : ℝ} {f : ℕ → ℝ}
    (hf : Summable f)
    (h : ∀ᶠ n in atTop, (iidCoefficientMeasure ν).real {x | u < F x n} ≤ f n) :
    ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ n in atTop, F x n ≤ u := by
  have hs : Summable (fun n => (iidCoefficientMeasure ν).real {x | u < F x n}) := by
    apply Summable.of_norm_bounded_eventually hf
    rw [Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using h
  simpa only [mem_setOf_eq,not_lt] using
    (ae_eventually_notMem_of_summable_measureReal (E := fun n => {x | u < F x n}) hs)

theorem dyadic_power_summable {p : ℝ} (hp : p < 0) :
    Summable (fun k : ℕ => ((↑((2:ℕ)^k)):ℝ)^p) := by
  have ht := summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hp)
  refine ht.congr fun k => ?_
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}

theorem dyadic_upper_ae (hL : 30 ≤ L) (hc : InwardChernoff L ν)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ k : ℕ in atTop, inner x (2^k) ≤ ceilingI L + ε := by
  let u := ceilingI L + min ε 1
  have hu : ceilingI L < u := lt_add_of_pos_right _ (lt_min he zero_lt_one)
  have hut : u ∈ Ioo (0:ℝ) 3 := ⟨(ceiling_ranges hL).1.1.trans hu,
    by unfold u; linarith [(ceiling_ranges hL).1.2,min_le_right ε 1]⟩
  obtain ⟨θ,hθ,hθ'⟩ := small_tilt hu
  obtain ⟨p,hp,hp'⟩ := exists_between (max_lt (by norm_num : (-3:ℝ) < 0) hθ')
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)).eventually
    (hc u hut θ hθ p (max_lt_iff.mp hp).1 (max_lt_iff.mp hp).2)
  filter_upwards [ae_count_upper (ν := ν) (fun x k => inner x (2^k)) (u := u)
    (dyadic_power_summable hp') ht] with x hx
  exact hx.mono fun k hk => hk.trans (add_le_add_right (min_le_left ε 1) _)

theorem outer_upper_ae (hL : 30 ≤ L) (hc : InwardChernoff L ν)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ n in atTop, outer x n ≤ ceilingO L + ε := by
  let u := ceilingO L + min ε 1
  have hu : ceilingO L < u := lt_add_of_pos_right _ (lt_min he zero_lt_one)
  have hut : u ∈ Ioo (0:ℝ) 3 := ⟨(ceiling_ranges hL).2.1.trans hu,
    by unfold u; linarith [(ceiling_ranges hL).2.2,min_le_right ε 1]⟩
  obtain ⟨p,hp,hp'⟩ := exists_between (max_lt (by norm_num : (-3:ℝ) < -1) (critical_exponent hu))
  have ht := hc u hut kacCriticalTilt ⟨kacCriticalTilt_spec.1, by linarith [critical_bracket.2]⟩ p
    (max_lt_iff.mp hp).1 (max_lt_iff.mp hp).2
  filter_upwards [ae_count_upper (ν := ν) outer (u := u) (Real.summable_nat_rpow.mpr hp')
    (ht.mono fun n hn => (outer_tail_le_inner u n).trans hn)] with x hx
  exact hx.mono fun n hn => hn.trans (add_le_add_right (min_le_left ε 1) _)

end KacChapterSeven
