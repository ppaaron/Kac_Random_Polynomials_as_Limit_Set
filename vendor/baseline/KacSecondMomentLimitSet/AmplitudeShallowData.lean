import KacSecondMomentLimitSet.AmplitudeData
import KacSecondMomentLimitSet.KernelRemainderEnvelope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacFiniteMomentLimitSet
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

noncomputable def amplitudeDataFilter (L : ℝ) (n h : ℕ) (t : ℝ) (a : ℕ → ℝ) : Finset ℕ :=
  localHighKernelFilter (finiteOutlierIndices (outlierThreshold L) n a)
    (fun i => amplitudeCost L i (a i)) t (h : ℝ)

theorem measurable_amplitudeDataFilter_card (L : ℝ) (n h : ℕ) (t : ℝ) :
    Measurable (fun a : ℕ → ℝ => (amplitudeDataFilter L n h t a).card) := by
  have hEq : (fun a : ℕ → ℝ => (amplitudeDataFilter L n h t a).card) =
      fun a => ((range (n + 1)).filter (fun i => outlierThreshold L i < |a i| ∧
        ((h : ℝ) / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / (h : ℝ))|) ≤ amplitudeCost L i (a i))).card := by
    funext a
    simp only [amplitudeDataFilter, localHighKernelFilter, finiteOutlierIndices, Finset.filter_filter]
  rw [hEq]
  have hm := measurable_finite_filter_card (range (n + 1))
    (fun i (a : ℕ → ℝ) => outlierThreshold L i < |a i| ∧
      ((h : ℝ) / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / (h : ℝ))|) ≤ amplitudeCost L i (a i)) (fun i _ =>
    (measurableSet_lt measurable_const (measurable_pi_apply i).abs).inter
      (measurableSet_le measurable_const ((measurable_amplitudeCost L i).comp (measurable_pi_apply i))))
  convert hm using 1
  funext a
  congr 1
  ext i
  simp only [Finset.mem_filter]

theorem measurable_amplitude_remainder_envelope (L t h : ℝ) (n : ℕ) :
    Measurable (fun a : ℕ → ℝ => highKernelRemainderEnvelope L
      (finiteOutlierIndices (outlierThreshold L) n a) t h) := by
  have hEq : (fun a : ℕ → ℝ => highKernelRemainderEnvelope L
      (finiteOutlierIndices (outlierThreshold L) n a) t h) =
      fun a => (2 * L * (h + 1)) * ∑ i ∈ range (n + 1), if outlierThreshold L i < |a i| then
        Real.exp (-(h / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|)) else 0 := by
    funext a
    simp only [highKernelRemainderEnvelope, finiteOutlierIndices, Finset.sum_filter]
  rw [hEq]
  exact (Finset.measurable_sum _ (fun i _ => Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply i).abs)
    measurable_const measurable_const)).const_mul _

noncomputable def amplitudeShallowGoodSet (L ε : ℝ) (S : Finset (Bool × ℕ))
    (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) : Set (ℕ → ℝ) :=
  ⋂ s ∈ S, {a |
    2 * (finiteOutlierIndices (outlierThreshold L) (n s) a).card + 8 ≤ ⌊(t s)⁻¹⌋₊ ∧
      ((amplitudeDataFilter L (n s) (h s) (t s) a).card : ℝ) *
        Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ) ∧
      highKernelRemainderEnvelope L (finiteOutlierIndices (outlierThreshold L) (n s) a)
        (t s) (h s : ℝ) ≤ Real.exp (-(h s : ℝ) / 32)}

theorem amplitudeShallowGoodSet_measurable (L ε : ℝ) (S : Finset (Bool × ℕ))
    (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) :
    MeasurableSet (amplitudeShallowGoodSet L ε S n h t) := by
  apply Finset.measurableSet_biInter
  intro s _hs
  have hJ := measurable_finiteOutlierIndices_card (outlierThreshold L) (n s)
  have hE := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_amplitudeDataFilter_card L (n s) (h s) (t s))
  exact (measurableSet_le ((hJ.const_mul 2).add_const 8) measurable_const).inter
    ((measurableSet_le (hE.mul_const _) measurable_const).inter
      (measurableSet_le (measurable_amplitude_remainder_envelope L (t s) (h s : ℝ) (n s)) measurable_const))

theorem amplitudeShallowGoodSet_filling_invariant
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (L ε : ℝ)
    (hMass : ∀ i, ν (truncationSet (outlierThreshold L i)) ≠ 0)
    (S : Finset (Bool × ℕ)) (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) :
    ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      cappedFilledRow (outlierThreshold L) z ∈ amplitudeShallowGoodSet L ε S n h t ↔
        z.1 ∈ amplitudeShallowGoodSet L ε S n h t := by
  filter_upwards [capped_fill_amplitude_data_preserved L hMass] with z hz
  have hE (s : Bool × ℕ) : amplitudeDataFilter L (n s) (h s) (t s) (cappedFilledRow (outlierThreshold L) z) =
      amplitudeDataFilter L (n s) (h s) (t s) z.1 := by
    unfold amplitudeDataFilter
    rw [hz.2 (n s), hz.1]
  simp only [amplitudeShallowGoodSet, Set.mem_iInter, Set.mem_setOf_eq, hE, hz.2]

end KacSecondMomentLimitSet
