import KacChapterSeven.UnitDifference
import KacChapterSeven.CoupledPaths
import KacSecondMomentLimitSet.SecondMomentQualitativeCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def unitPath (h : Path) (s : ℕ) (w : ArraySpace) : Path := fun i => unitValue h s (w i)
def pairStage (h : Path) (s : ℕ) (w : ArraySpace) := (unitPath h (s+1) w, unitPath h s w)

variable {h L : Path} (hp : SparseParameters h L)
include hp

theorem unit_preserving (s : ℕ) :
    MeasurePreserving (unitPath h s) (sampleLaw h L) (iidCoefficientMeasure (unitLaw h L s)) := by
  letI := layerSpace_probability hp
  exact ⟨measurable_pi_lambda _ fun i => (measurable_unit h s).comp (measurable_pi_apply i),
    Measure.infinitePi_map_pi _ (f := fun _ => unitValue h s) (fun _ => measurable_unit h s)⟩

theorem stage_failure_probability (s : ℕ) {β : Bool → ℝ} (hβ : ∀ σ, |β σ| = 1)
    {u q : ℝ} (hu : 0 < u) (hq : 0 < q) (hsmall : h s ≤ q*u^2/64)
    {n : ℕ} (hn : 0 < n) :
    (sampleLaw h L).real (pairStage h s ⁻¹' signedPrefixFailure β (u/2) n) ≤ q/2 := by
  letI := layerSpace_probability hp
  letI := sample_probability hp
  let X (i : ℕ) (w : ArraySpace) := gain h s (w i)
  have hm (i : ℕ) : Measurable (X i) := (gain_meas h s).comp (measurable_pi_apply i)
  have hi : iIndepFun X (sampleLaw h L) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => layerSpaceLaw h L)
      (X := fun _ => gain h s) (fun _ => gain_meas h s)
  have h2 (i : ℕ) : MemLp (X i) 2 (sampleLaw h L) :=
    (gain_mem hp s).comp_measurePreserving (sample_eval hp i)
  have hz (i : ℕ) : (∫ ω, X i ω ∂sampleLaw h L) = 0 :=
    ((sample_eval hp i).hasLaw.integral_comp (gain_mem hp s).1).trans (gain_mean hp s)
  have hv (i : ℕ) : (∫ ω, X i ω ^ 2 ∂sampleLaw h L) ≤ h s :=
    ((sample_eval hp i).hasLaw.integral_comp (gain_mem hp s).integrable_sq.1).trans_le
      (gain_square hp s)
  have he (b : Bool) := single_sign_tail hu hm hi h2 hz hv hn (hβ b)
  have hs : pairStage h s ⁻¹' signedPrefixFailure β (u/2) n ⊆
      signEvent X n (u/2 * √n) (β true) ∪ signEvent X n (u/2 * √n) (β false) := by
    rintro w ⟨i,hi',b,hb⟩
    cases b
    · exact Or.inr ⟨i,hi',hb⟩
    · exact Or.inl ⟨i,hi',hb⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add (he true) (he false)).trans ?_))
  rw [← add_div,div_le_iff₀ (sq_pos_of_pos hu)]
  linarith only [hsmall,mul_pos hq (sq_pos_of_pos hu)]

end KacChapterSeven
