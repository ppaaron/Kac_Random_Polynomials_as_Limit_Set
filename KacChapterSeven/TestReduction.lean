import KacChapterSeven.GroupTests

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def TestGoal :=
  ∃ M r₀ : ℕ, GroupSizes M r₀ ∧
    ∀ᶠ L : ℝ in atTop, ∀ m b, InwardParameters L m b →
      ∀ᶠ n : ℕ in atTop, ∀ R : Measure GapArray, IsProbabilityMeasure R →
        GroupTests m b L M n r₀ R

theorem groupLevel_growth : Tendsto groupLevel atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_log_natCast_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4))

theorem group_sizes : ∀ᶠ M : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop, GroupSizes M r₀ := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 densityPrice_small
  filter_upwards [eventually_ge_atTop (10^16),tendsto_log_natCast_atTop.eventually
    (eventually_ge_atTop 2000)] with M hM hl
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop D,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (10^12))] with r hr hd hh
  exact ⟨hM,hl,hr,hh,fun i hi => hD i (hd.trans hi)⟩

theorem ordinary_of_tests (h : TestGoal) :
    ∀ᶠ L : ℝ in atTop, ∀ m b, InwardParameters L m b → OrdinaryEstimate m b L := by
  obtain ⟨M,r₀,hs,hg⟩ := h
  filter_upwards [hg,eventually_ge_atTop 30] with L ht hL m b hp
  refine ⟨M,by have := hs.size; omega,?_⟩
  intro θ _ P
  filter_upwards [ht m b hp,groupLevel_growth.eventually (eventually_ge_atTop r₀),
    count_budget hL hs.size,groupCutoff_upper hL,eventually_ge_atTop 3] with n he hr hc hh hn R hv
  exact group_estimate_of_tests hp hL hv hs hn hr hc hh θ (he _
    (hv.shifted_prob (all_scales hp (by linarith)) hL θ))

theorem example_two_of_tests (h : TestGoal) : ExampleTwo :=
  example_two_of_ordinary (ordinary_of_tests h)

theorem theorem_1_4_of_tests (h : TestGoal) : Theorem14 :=
  theorem_1_4_of_ordinary (ordinary_of_tests h)

end KacChapterSeven
