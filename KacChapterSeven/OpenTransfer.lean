import KacChapterSeven.CharEstimate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Uniform lower bound on the probability of a fixed open witness.
The input laws and the arrays of weights may vary at every step. -/
theorem open_transfer {μ : Measure E} [IsProbabilityMeasure μ] {U : Set E}
    (ho : IsOpen U) {p : ℝ} (hp : 0 ≤ p) (hu : p < μ.real U) :
    ∃ δ > (0:ℝ), ∀ ν : Measure E, IsProbabilityMeasure ν → charClose ν μ δ →
      p < ν.real U := by
  by_contra! h
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  choose ν hν hc hl using fun n => h (ε n) (by unfold ε; positivity)
  let M : ℕ → ProbabilityMeasure E := fun n => ⟨ν n,hν n⟩
  let Q : ProbabilityMeasure E := ⟨μ,inferInstance⟩
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto M atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hc n t) ?_
    simpa only [zero_mul] using he.mul_const (8*‖t‖^3+‖t‖^2)
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hm ho
  have hlt : ENNReal.ofReal p < liminf (fun i => (M i : Measure E) U) atTop :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top μ U)).mpr hu) hh
  obtain ⟨n,hn⟩ := (eventually_lt_of_lt_liminf hlt).exists
  exact (hl n).not_gt ((ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top (ν n) U)).mp hn)

end KacChapterSeven
