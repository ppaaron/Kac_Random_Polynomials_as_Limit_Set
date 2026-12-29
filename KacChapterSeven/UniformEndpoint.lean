import KacChapterSeven.IntervalBound
import KacChapterSeven.UniformEndpointBudget
import KacChapterSeven.TailUnion
import KacSecondMomentLimitSet.EndpointBudgetSummability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def edgeFailure (B ε : ℝ) (b : ℕ) : Set Path :=
  {x | ∃ n ∈ Finset.Ico (2^b) (2 * 2^b), ∃ reverse σ : Bool,
    ε * dyadicLogScale b <
      (realRootCount (kacPolynomial (fun j =>
        (rowSign σ)^j * endpointCoefficientRow reverse n x j) n)
        (Icc (1 - (dyadicLogScale b)^B / (2:ℝ)^b) 1) : ℝ)}

theorem edge_cover {ε B : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, edgeFailure B ε b ⊆
      endpointBlockRootEvent b (endpointSpatialDepth B (dyadicLogScale b))
        (endpointRootThreshold B ε (dyadicLogScale b)) := by
  filter_upwards [dyadicLogScale_tendsto.eventually (endpointRootThreshold_total_le hB.le hε),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with b htot ht
  rintro x ⟨n,hn,r,σ,hx⟩
  refine ⟨n,hn,r,σ,Nat.cast_le (α := ℝ) |>.mp ?_⟩
  rw [Nat.cast_mul]
  have hl := (endpointSpatialDepth_power_bounds hB.le ht).1
  apply htot.trans
  apply hx.le.trans
  apply Nat.cast_le.mpr
  apply realRootCount_mono
  intro y hy
  refine ⟨?_,hy.2⟩
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (2:ℝ)^b)) _).trans hy.1

theorem uniform_edge_single {V ε B : ℝ} (hv : 0 < V) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ h L, SparseParameters h L → ∀ s : ℕ, Vstage h s ≤ V →
      (iidCoefficientMeasure (unitLaw h L s)).real (edgeFailure B ε b) ≤ endpointSummableBudget b := by
  have hr : 0 < intervalRadius V := by unfold intervalRadius; positivity
  filter_upwards [uniform_endpoint_summable_probability hr (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hB hε,edge_cover hB hε] with b hp hc
  intro h L hm s hs
  letI := unit_probability hm s
  obtain ⟨h2,h0,h1⟩ := unit_standard hm s
  exact (measureReal_mono hc).trans (hp _ h2 h0 h1 (unit_interval_gap hm hs))

/-- Summed version of the endpoint-strip estimate (C.37). It holds for
both signs and both orders of the coefficients, with a threshold uniform
over every finite stage of bounded variance, including arbitrary amplitudes. -/
theorem uniform_edge_tail {V ε B η : ℝ} (hv : 0 < V) (hB : 0 < B) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ h L, SparseParameters h L → ∀ s : ℕ, Vstage h s ≤ V →
      (iidCoefficientMeasure (unitLaw h L s)).real (lateVisit (edgeFailure B ε) m) ≤ η := by
  have hd (b) : 0 ≤ endpointSummableBudget b := by unfold endpointSummableBudget; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_edge_single hv hB hε)
  filter_upwards [eventually_ge_atTop N,
    uniform_late_visit (Ω := Path) hd summable_endpoint_budget hη] with m hm hc
  intro h L hp s hs
  letI := unit_probability hp s
  exact hc _ _ fun b hb => hN b (hm.trans hb) h L hp s hs

end KacChapterSeven
