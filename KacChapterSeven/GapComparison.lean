import KacChapterSeven.GapZoneCount

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapPoints (L : ℝ) (n : ℕ) (b : Path) (z : GapWorld) :=
  byDegree b (gapSplice L (gapTrim n) n z)

/-- The upper comparison (C.14), with the stationary reference intervals enlarged to whole gaps.
The two signs are treated together, including all marked outlier terms. -/
theorem gap_comparison {m b : Path} {L ε : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (he : 0 < ε) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {R : ℕ → Measure GapSample},
    GapEnvironment m b L P n R →
      (gapExperiment m R).real {z |
        gapTotal L n (rotatedCount L) z + ε*Real.log n < gapCount L n (gapPoints L n b z)}
        ≤ 3*(n:ℝ)^(-4:ℝ) := by
  have hm := all_scales hp (by linarith)
  letI := (inward_heavy hp hL).1
  letI : IsProbabilityMeasure (iidCoefficientMeasure (inwardLaw m b)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => inwardLaw m b)))
  obtain ⟨δ,hd,hs⟩ := short_annuli_tail hp hL (half_pos he) (by norm_num : (0:ℝ)<4)
  obtain ⟨P,hP⟩ := gap_window_comparison hp hL (by positivity : 0 < δ/64)
  refine ⟨P,?_⟩
  filter_upwards [hP,hs,gap_zone_upper (b:=b) (δ:=δ) hm hL (half_pos he)]
    with n hw ha hc R h
  letI := h.world hm
  have hf := h.coefficients hp hL (gapTrim n)
  have h₁ := (preserved_bound hf _).trans (ha (fun _ => 1) (by intro i; norm_num))
  have h₂ := (preserved_bound hf _).trans (ha (fun _ => -1) (by intro i; norm_num))
  have hu := (measureReal_union_le _ _).trans (add_le_add (hw h)
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)))
  refine (measureReal_mono ?_).trans (hu.trans_eq (by ring))
  intro z hz
  by_contra hh
  have hx := not_or.mp hh
  have hv := hc z (not_not.mp hx.1) (not_or.mp hx.2).1 (not_or.mp hx.2).2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv
  exact hz.not_ge hv

end KacChapterSeven
