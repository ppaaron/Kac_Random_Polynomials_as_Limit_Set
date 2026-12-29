import KacChapterSeven.ReferenceBottom

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def LocalTestGoal :=
  ∀ᶠ M : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ L : ℝ in atTop, ∀ m b,
    InwardParameters L m b → ∀ᶠ n : ℕ in atTop, ∀ k < gapHorizon L n,
      ∀ i r, GroupScale L n i k r → r₀ ≤ r → r ≤ groupLevel n →
      ∀ R : Measure GapArray, IsProbabilityMeasure R →
        groupTest m b L M n i r₀ r R (referenceEvents m M r₀)

theorem tests_of_local (h : LocalTestGoal) : TestGoal := by
  obtain ⟨M,hm,hh⟩ := (group_sizes.and h).exists
  obtain ⟨r₀,⟨hs,hc⟩,hv⟩ := ((hm.and (refPoint_power M)).and hh).exists
  refine ⟨M,r₀,hs,?_⟩
  filter_upwards [hv,eventually_ge_atTop 30] with L hl hL m b hp
  have hM : 0 < M := by have := hs.size; omega
  filter_upwards [hl m b hp,groups_deep hL hM,groupLevel_growth.eventually
    (eventually_ge_atTop r₀)] with n hn hd hr R hR
  have h' (i) (hi : i ∈ groupTops L M n) : ∃ k, GroupScale L n i k r₀ := by
    obtain ⟨k,_,hg⟩ := hd i hi
    exact ⟨k,hg _ hs.base hr⟩
  refine ⟨_,reference_family hp hs hc h' R,?_⟩
  intro i hi r hmem
  obtain ⟨k,hk,hg⟩ := hd i hi
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hmem
  exact hn k hk i r (hg r (hs.base.trans ha) hb) ha hb R hR

theorem example_two_of_local (h : LocalTestGoal) : ExampleTwo :=
  example_two_of_tests (tests_of_local h)

theorem theorem_1_4_of_local (h : LocalTestGoal) : Theorem14 :=
  theorem_1_4_of_tests (tests_of_local h)

end KacChapterSeven
