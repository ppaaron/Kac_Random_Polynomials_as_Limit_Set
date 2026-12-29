import KacChapterSeven.WideConclusion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def ErrorGoal :=
  ∀ᶠ M : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ L : ℝ in atTop, ∀ m b,
    InwardParameters L m b → ∀ᶠ n : ℕ in atTop, ∀ k < gapHorizon L n,
      ∀ i r, GroupScale L n i k r → WindowSize M r → 3 ≤ r₀ → r₀ ≤ r → r ≤ groupLevel n →
        ∀ z, GroupSample m b L n z → 10*allowanceD m L M n i z ≤ r →
          allowanceF m L r₀ n i z < r →
          (ratePower r 10100 ≤ L → NarrowError m b L M n i r (2*windowWidth M r L) z) ∧
          (L ≤ ratePower r 10100 → z.2 ∉ wideBad m i r (windowWidth M r L) →
            WideError m b L M n i r (windowWidth M r L) z)

theorem local_of_error (h : ErrorGoal) : LocalTestGoal := by
  filter_upwards [window_sizes,h] with M hm hM
  obtain ⟨q,hq⟩ := eventually_atTop.1 hm
  filter_upwards [eventually_ge_atTop q,eventually_ge_atTop 3,hM] with r₀ hr₀ hh hr
  filter_upwards [base_spacing r₀,hr] with L hL hl m b hp
  filter_upwards [hl m b hp] with n hn k hk i r g ha hb R hR
  have hs := hq r (hr₀.trans ha)
  have hc := hn k hk i r g hs hh ha hb
  by_cases he : ratePower r 10100 ≤ L
  · exact narrow_test g hp hs he hL.2 (fun z hz hd hf => (hc z hz hd hf).1 he) R
  have hv := (lt_of_not_ge he).le
  have ht : r₀ < r := lt_of_le_of_ne ha (fun he' => he (he' ▸ hL.1))
  exact wide_test g hp hs hv rfl ht
    (fun z hz => (hc z hz.1 hz.2.1 hz.2.2.1).2 hv hz.2.2.2) R

theorem example_two_of_error (h : ErrorGoal) : ExampleTwo :=
  example_two_of_local (local_of_error h)

theorem theorem_1_4_of_error (h : ErrorGoal) : Theorem14 :=
  theorem_1_4_of_local (local_of_error h)

end KacChapterSeven
