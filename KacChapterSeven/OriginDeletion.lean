import KacChapterSeven.OriginCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

open scoped Classical in
def originDeletion (s : ℝ) (n : ℕ) (ξ : Path) :=
  (Finset.range (n+1)).filter fun i => ξ i ∈ originException s i

theorem origin_deletion_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : Integrable (fun x : ℝ => x) ν) (hd : IntervalDensity ν)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (u : ℝ) :
    (iidCoefficientMeasure ν).real {ξ | u ≤ ((originDeletion s n ξ).card:ℝ)} ≤
      Real.exp (-s*u+originCost ν) := by
  classical
  let P := iidCoefficientMeasure ν
  let E (i : ℕ) := {ξ : Path | ξ i ∈ originException s i}
  have hE (i : ℕ) : MeasurableSet (E i) :=
    (measurable_pi_apply i) (origin_exception_meas s i)
  have hInd : iIndepFun (fun i => (E i).indicator (fun _ => (1 : ℝ))) P := by
    have h := (iidCoefficient_independent ν).comp (fun i => (originException s i).indicator
      (fun _ => (1 : ℝ))) (fun i => measurable_const.indicator (origin_exception_meas s i))
    convert h using 1
  have hCount (ξ : Path) : ((originDeletion s n ξ).card : ℝ) =
      ∑ i ∈ Finset.range (n+1), (E i).indicator (fun _ => (1 : ℝ)) ξ := by
    simp only [originDeletion,Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum,
      Set.indicator_apply,Set.mem_setOf_eq,E]
    push_cast
    rfl
  have hP (i : ℕ) : P.real (E i) = ν.real (originException s i) := by
    have he := map_measureReal_apply (μ:=P) (measurable_pi_apply i :
      Measurable (fun ξ : Path => ξ i)) (origin_exception_meas s i)
    unfold P at he
    rw [(iidCoefficient_hasLaw ν i).map_eq] at he
    exact he.symm
  obtain ⟨hi,hb⟩ := independent_event_count_exponential_bound E hE hInd (Finset.range (n+1)) s
  simp_rw [←hCount] at hi hb
  simp_rw [hP] at hb
  rw [Real.exp_add]
  exact (measure_ge_le_exp_mul_mgf u hs hi).trans
    (mul_le_mul_of_nonneg_left (hb.trans (Real.exp_le_exp.mpr (origin_cost_bound hv hd s _)))
      (Real.exp_pos _).le)

theorem origin_deletion_small {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : Integrable (fun x : ℝ => x) ν) (hd : IntervalDensity ν) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, (iidCoefficientMeasure ν).real
      {ξ | (A+1)*√(Real.log n) ≤ ((originDeletion (√(Real.log n)) n ξ).card:ℝ)} ≤
        (n:ℝ)^(-A) := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (originCost ν)),eventually_ge_atTop 1]
    with n hn hn'
  change originCost ν ≤ Real.log n at hn
  apply (origin_deletion_tail hv hd (Real.sqrt_nonneg _) _ _).trans
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn'
  linarith only [hn,congrArg (fun t => (A+1)*t) (Real.sq_sqrt (Real.log_nonneg hh))]

end KacChapterSeven
