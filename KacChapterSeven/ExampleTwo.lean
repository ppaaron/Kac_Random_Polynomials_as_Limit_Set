import KacChapterSeven.WideVerified

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem error_estimates : ErrorGoal := by
  refine Eventually.of_forall fun M => Eventually.of_forall fun r₀ => ?_
  filter_upwards [eventually_ge_atTop (10^6:ℝ)] with L hL m b hp
  have hL' : 30 ≤ L := by linarith
  have hh : Tendsto gapTrim atTop atTop :=
    (tendsto_pow_atTop (α:=ℝ) (by decide : 10 ≠ 0)).comp gapUnit_growth
  filter_upwards [gapHorizon_bound hL',trim_log 100,hh.eventually (eventually_ge_atTop L),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 3)] with n hn ht hl hu
  intro k hk i r g h hb he _ z hz _ hf
  have H : ErrorSetup m b L M n k i r₀ r :=
    ⟨hp,g,h,hL,hb,he,hk,hk.le.trans hn.2,ht,hu,hl⟩
  exact ⟨H.narrow_verified hz hf,H.wide_verified hz hf⟩

theorem local_test_verified : LocalTestGoal := local_of_error error_estimates

/-- Section 7(ii). Both endpoints lie strictly inside the finite-moment interval. -/
theorem example_two_verified : ExampleTwo := example_two_of_local local_test_verified

end KacChapterSeven
