import KacChapterSeven.OrdinaryRootLower

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem ordinary_outside_gaps {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) :
    ∀ᵐ u ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ v : ℕ in atTop,
      1.34*rho L*dyadicLogScale v ≤
        (realRootCount (kacPolynomial u (2^v)) (Icc (-1) 1 \ gapRegion m):ℝ) := by
  filter_upwards [ordinary_root_lower hp hL] with u hu
  filter_upwards [hu] with v hv
  let P := kacPolynomial u (2^v)
  have hs : Icc (-1:ℝ) 1 ⊆ (Icc (-1:ℝ) 1 \ gapRegion m) ∪ gapRegion m := by
    intro x hx
    by_cases h : x ∈ gapRegion m
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((realRootCount_mono P hs).trans
    (realRootCount_union_le _ _ _))
  rw [Nat.cast_add] at hc
  exact le_of_add_le_add_right (hv.trans hc)

def GapLower (L : ℝ) (m b : Path) :=
  ∀ ε > (0:ℝ), ∀ᵐ u ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ v : ℕ in atTop,
    (gapShare L*(1/π)-ε)*dyadicLogScale v ≤
      (realRootCount (kacPolynomial u (2^v)) (gapRegion m):ℝ)

theorem lower_of_gaps {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) (hg : GapLower L m b) : DyadicLower L (inwardLaw m b) := by
  intro ε hε
  filter_upwards [ordinary_root_lower hp hL,hg ε hε] with u ho hu
  filter_upwards [ho,hu,eventually_gt_atTop 0] with v hv hq hpos
  have ht : 0 < dyadicLogScale v := by
    rw [dyadicLogScale_eq]
    exact mul_pos (Nat.cast_pos.mpr hpos) (Real.log_pos (by norm_num))
  have hlog : Real.log (↑((2:ℕ)^v):ℝ) = dyadicLogScale v := by
    rw [dyadicLogScale_eq]
    push_cast
    rw [Real.log_pow]
  rw [inner,normalizedRootCount,hlog,le_div_iff₀ ht,floorI]
  dsimp only at hv
  linarith only [hv,hq]

def GapAndChernoff : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ m b, InwardParameters L m b →
    InwardChernoff L (inwardLaw m b) ∧ GapLower L m b

theorem example_two_of_gap_and_chernoff (h : GapAndChernoff) : ExampleTwo := by
  apply example_two_of_two_estimates
  filter_upwards [h,eventually_ge_atTop ((10:ℝ)^12)] with L hv hL
  intro m b hp
  exact ⟨(hv m b hp).1,lower_of_gaps hp hL (hv m b hp).2⟩

end KacChapterSeven
