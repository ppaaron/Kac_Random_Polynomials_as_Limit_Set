import KacChapterSeven.BoundedCountMoment
import KacChapterSeven.StageEvents
import KacLimitSet2611.PartitionCandidateCells
import KacSecondMomentLimitSet.GaussianUnitTestCountBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def jetTest (a : ℝ) (m : ℕ) (δ : ℝ) : Set Path :=
  gaussianEndpointCellBad a (a+1) δ ∪ gaussianGridJetCellBad a m δ

def testCount (N m : ℕ) (a δ : ℝ) :=
  finiteCandidateCellCount (fun i : Fin N => jetTest (a+i.val) m δ)

theorem measurable_testCount (N m : ℕ) (a δ : ℝ) :
    Measurable (testCount N m a δ) :=
  measurable_finiteCandidateCellCount _ (fun _ =>
    (measurableSet_gaussianEndpointCellBad _ _ _).union (measurableSet_gaussianGridJetCellBad _ _ _))

theorem testCount_moment (N m : ℕ) (a : ℝ) {δ t : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (he : 2 * (4*δ) ≤ Real.exp (-(128*t)))
    (hg : ((m:ℝ)+2)*(8*(2*δ)^2) ≤ Real.exp (-(128*t))) :
    Integrable (fun x => Real.exp (t*(testCount N m a δ x:ℝ))) gaussianCoefficientMeasure ∧
    cgf (fun x => (testCount N m a δ x:ℝ)) gaussianCoefficientMeasure t ≤ 2*N+128 := by
  classical
  apply bounded_count_moment (N:=N) (measurable_testCount _ _ _ _)
  · intro x
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N))
      (fun i => x ∈ jetTest (a+i.val) m δ)
  intro j
  let A := fun i : Fin N => gaussianEndpointCellBad (a+i.val) (a+i.val+1) δ
  let B := fun i : Fin N => gaussianGridJetCellBad (a+i.val) m δ
  let r := fun (E : Fin N → Set Path) => {x | (j:ℝ)/2 * 1 ≤ (finiteCandidateCellCount E x:ℝ)}
  have h : {x | j ≤ testCount N m a δ x} ⊆ r A ∪ r B := by
    intro x hx
    have hs : (j:ℝ) ≤ (finiteCandidateCellCount A x : ℝ) + (finiteCandidateCellCount B x : ℝ) := by
      exact_mod_cast (show j ≤ testCount N m a δ x from hx).trans
        (finiteCandidateCellCount_union_le A B x)
    simp only [mem_union, r, mem_setOf_eq, mul_one]
    by_cases hl : (j:ℝ)/2 ≤ finiteCandidateCellCount A x
    · left; linarith
    · right; linarith
  let D := t*j-N*Real.log 2
  have hr : 64*(D+N*Real.log 2) ≤ (128*t)*((j:ℝ)/2) := by unfold D; linarith
  have hn : (N:ℝ) ≤ (N:ℝ) * 1 := by simp
  have h1 := gaussian_unit_endpoint_test_count_tail N a (by positivity) (by norm_num) hd hn hr he
  have h2 := gaussian_unit_grid_jet_test_count_tail N m a (by positivity) (by norm_num) hd hn hr hg
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq ?_))
  rw [mul_one,show -D = (N:ℝ)*Real.log 2 - t*j by unfold D; ring]
  ring

end KacChapterSeven
