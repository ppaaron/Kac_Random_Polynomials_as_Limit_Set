import KacChapterSeven.NarrowSharp

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem narrow_test {M n k r r₀ i : ℕ} {L : ℝ} {m b : Path}
    (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hr : WindowSize M r) (hl : ratePower r 10100 ≤ L)
    (hc : NarrowSpacing r₀ L (Real.exp (-ratePower r₀ 5000000)) (ratePower r₀ 5000000))
    (he : ∀ z, GroupSample m b L n z → 10*allowanceD m L M n i z ≤ r →
      allowanceF m L r₀ n i z < r → NarrowError m b L M n i r (2*windowWidth M r L) z)
    (R : Measure GapArray) :
    groupTest m b L M n i r₀ r R (referenceEvents m M r₀) := by
  let X := 2*windowWidth M r L
  have hx : 1 ≤ X := by unfold X; linarith [hr.wide g.large]
  have hu := hr.narrow hl
  refine ⟨_,g.narrow_price hp hr (zero_le_one.trans hx) hu (hr.width g.large).2 R,?_⟩
  intro z hz hd hf hb
  have hh := he z hz hd hf
  refine ⟨max_lt (hh.thin g hp hr hl hx hu hz (abs_one) hd hb)
    (hh.thin g hp hr hl hx hu hz (by norm_num : |(-1:ℝ)| = 1) hd hb),?_⟩
  intro h
  subst r₀
  exact max_le (hh.sharp g hp hr hl hx hu hz (abs_one) hd hb hc)
    (hh.sharp g hp hr hl hx hu hz (by norm_num : |(-1:ℝ)| = 1) hd hb hc)

end KacChapterSeven
