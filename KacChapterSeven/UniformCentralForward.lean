import KacChapterSeven.ForwardComparison
import KacChapterSeven.GaussianCountLate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

theorem central_sum_close {ε T x y a b : ℝ} (he : 0 < ε)
    (ht : 4 / ε ≤ T) (hx : |x-a| ≤ ε/8*T+1) (hy : |y-b| ≤ ε/8*T+1)
    (hg : |(a+b) / T - 1/π| ≤ ε/4) : |x+y - (1/π)*T| ≤ ε*T := by
  have hT : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hlow := (div_le_iff₀ he).mp ht
  have hgauss := abs_le.mp hg
  have h₁ := (le_div_iff₀ hT).mp (le_sub_iff_add_le.mp hgauss.1)
  have h₂ := (div_le_iff₀ hT).mp (sub_le_iff_le_add.mp hgauss.2)
  have hax := abs_le.mp hx
  have hay := abs_le.mp hy
  rw [abs_le]
  constructor <;> linarith only [hax.1,hax.2,hay.1,hay.2,h₁,h₂,hlow]

theorem uniform_central_forward {V ε : ℝ} (hv : 0 < V) (he : 0 < ε) :
    UniformCentralTail V (centralForward ε) := by
  obtain ⟨cut,p,hcut,hp,h⟩ := stage_forward_core_comparison hv (show 0 < ε / 8 by positivity)
  refine ⟨cut,p,hcut,hp,?_⟩
  intro N r hr
  obtain ⟨m₀,hRep⟩ := h N
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (dyadicLogScale_tendsto.eventually (eventually_ge_atTop (4 / ε)))
  filter_upwards [hRep _ (half_pos hr),gaussian_central_late (show 0 < ε / 4 by positivity)
    (half_pos hr),eventually_ge_atTop B] with m hrep hg hm
  intro ν _ hν Q hCouple hPrefix
  letI := hCouple.1
  have hX := geometricOriginalPath_preserving hCouple.2.1 m₀
  have hG := geometricGaussianPath_preserving hCouple.2.2 m₀
  rw [← hX.measureReal_preimage (measurable_lateVisit (centralForward_measurable ε) m).nullMeasurableSet]
  obtain ⟨E,hE,hgood⟩ := (hrep ν hν Q hCouple hPrefix).both (hg.pull hG)
  apply le_trans _ (hE.trans (by linarith))
  refine measureReal_mono ?_
  intro sample hx
  by_contra hno
  obtain ⟨b,hb,n,hn,hbad⟩ := hx
  have hcomp := (hgood sample hno).1 b hb n hn
  have hGauss := (hgood sample hno).2 b hb
  exact (not_lt_of_ge (central_sum_close he (hB b (hm.trans hb))
    (hcomp false) (hcomp true) hGauss)) hbad

end KacChapterSeven
