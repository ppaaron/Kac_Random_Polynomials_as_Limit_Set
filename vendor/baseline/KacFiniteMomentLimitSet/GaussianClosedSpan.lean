import KacFiniteMomentLimitSet.GaussianWeightedSeries
import KacLimitSet2611.PathDerivative

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Set Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def gaussianCoefficientClosedSpan : Submodule ℝ (Lp ℝ 2 gaussianCoefficientMeasure) :=
  (Submodule.span ℝ (range gaussianCoefficientL2)).topologicalClosure

theorem gaussian_l2_law_isClosed :
    IsClosed {f : Lp ℝ 2 gaussianCoefficientMeasure | HasGaussianLaw f gaussianCoefficientMeasure} := by
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  exact gaussianL2_limit hf hlim

theorem gaussian_coefficient_finite_span_law {f : Lp ℝ 2 gaussianCoefficientMeasure}
    (hf : f ∈ Submodule.span ℝ (range gaussianCoefficientL2)) : HasGaussianLaw f gaussianCoefficientMeasure := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let N : ℕ := c.support.sup id + 1
  have hSupport : c.support ⊆ range N := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hSum : c.sum (fun n a => a • gaussianCoefficientL2 n) =
      ∑ n ∈ range N, c n • gaussianCoefficientL2 n := by
    apply sum_subset hSupport
    intro n _ hn
    rw [Finsupp.notMem_support_iff.mp hn]
    exact zero_smul _ _
  rw [← hc, hSum]
  exact gaussianL2_range_sum gaussianCoefficientL2 gaussianCoefficientL2_gaussian gaussianCoefficientL2_independent c N

theorem gaussianCoefficientClosedSpan_hasGaussianLaw {f : Lp ℝ 2 gaussianCoefficientMeasure}
    (hf : f ∈ gaussianCoefficientClosedSpan) : HasGaussianLaw f gaussianCoefficientMeasure := by
  exact (closure_minimal (fun _ h => gaussian_coefficient_finite_span_law h) gaussian_l2_law_isClosed) hf

theorem gaussianCoefficientClosedSpan_isClosed : IsClosed (gaussianCoefficientClosedSpan : Set (Lp ℝ 2 gaussianCoefficientMeasure)) :=
  Submodule.isClosed_topologicalClosure _

theorem gaussianCoefficientL2_mem_closedSpan (n : ℕ) : gaussianCoefficientL2 n ∈ gaussianCoefficientClosedSpan :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span (mem_range_self n))

theorem gaussianWeightedSeriesL2_mem_closedSpan {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    gaussianWeightedSeriesL2 a ∈ gaussianCoefficientClosedSpan := by
  apply gaussianCoefficientClosedSpan_isClosed.mem_of_tendsto (gaussianWeightedSeriesL2_summable ha).hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro N
  apply gaussianCoefficientClosedSpan.sum_mem
  intro n _
  exact gaussianCoefficientClosedSpan.smul_mem (a n) (gaussianCoefficientL2_mem_closedSpan n)

theorem gaussianClosedSpan_finiteJoint {ι : Type*} [Fintype ι]
    (F : ι → Lp ℝ 2 gaussianCoefficientMeasure) (hF : ∀ i, F i ∈ gaussianCoefficientClosedSpan) :
    HasGaussianLaw (fun ω i => F i ω) gaussianCoefficientMeasure := by
  classical
  apply gaussian_pi_of_linearCombinations (fun i => (F i : (ℕ → ℝ) → ℝ)) (fun i => (Lp.memLp (F i)).aemeasurable)
  intro c
  have hSum : (∑ i, c i • F i) ∈ gaussianCoefficientClosedSpan := by
    apply gaussianCoefficientClosedSpan.sum_mem
    intro i _
    exact gaussianCoefficientClosedSpan.smul_mem (c i) (hF i)
  exact (gaussianCoefficientClosedSpan_hasGaussianLaw hSum).congr (l2_weighted_finset_sum_ae univ c F)

theorem deriv_mem_gaussianClosedSpan (f : ℝ → Lp ℝ 2 gaussianCoefficientMeasure)
    (hf : ∀ u, f u ∈ gaussianCoefficientClosedSpan) (u : ℝ) : deriv f u ∈ gaussianCoefficientClosedSpan := by
  by_cases hDiff : DifferentiableAt ℝ f u
  · apply gaussianCoefficientClosedSpan_isClosed.mem_of_tendsto (tendsto_path_differenceQuotient hDiff.hasDerivAt)
    apply Eventually.of_forall
    intro n
    exact gaussianCoefficientClosedSpan.smul_mem _ (gaussianCoefficientClosedSpan.sub_mem (hf _) (hf _))
  · rw [deriv_zero_of_not_differentiableAt hDiff]
    exact gaussianCoefficientClosedSpan.zero_mem

theorem iteratedDeriv_mem_gaussianClosedSpan (f : ℝ → Lp ℝ 2 gaussianCoefficientMeasure)
    (hf : ∀ u, f u ∈ gaussianCoefficientClosedSpan) (n : ℕ) (u : ℝ) :
    iteratedDeriv n f u ∈ gaussianCoefficientClosedSpan := by
  induction n generalizing u with
  | zero => simpa only [iteratedDeriv_zero] using hf u
  | succ n ih => rw [iteratedDeriv_succ]; exact deriv_mem_gaussianClosedSpan _ ih u

theorem gaussianSechL2_mem_closedSpan (u : ℝ) : gaussianSechL2 u ∈ gaussianCoefficientClosedSpan :=
  gaussianWeightedSeriesL2_mem_closedSpan (summable_abs_sechFeature u)

theorem gaussianSechL2_iteratedDeriv_finiteJoint {ι : Type*} [Fintype ι] (n : ι → ℕ) (u : ι → ℝ) :
    HasGaussianLaw (fun ω i => iteratedDeriv (n i) gaussianSechL2 (u i) ω) gaussianCoefficientMeasure :=
  gaussianClosedSpan_finiteJoint _ (fun i => iteratedDeriv_mem_gaussianClosedSpan _ gaussianSechL2_mem_closedSpan (n i) (u i))

end KacFiniteMomentLimitSet
