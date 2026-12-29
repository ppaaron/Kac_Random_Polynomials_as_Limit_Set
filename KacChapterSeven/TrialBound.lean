import KacChapterSeven.TrialProfiles

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem trial_below_bound {m : ℕ} (hm : 0 < m) {c s η δ ε : ℝ} (ha : 0 ≤ c) (hs : 0 < s)
    (htilt : deriv kacPressure s=c) (hJ : 1 < c*s-kacPressure s) (hJ' : c*s-kacPressure s < 2)
    (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+c/m)+δ ≤ ε/8) :
    ∀ᶠ M : ℕ in atTop, ∀ K B : ℕ, 2*M*B ≤ K → let J := c*s-kacPressure s
      gaussianBilateralMeasure.real (trialBelow K M (c-η)) ≤
        Real.exp (-(B:ℝ) * ((M:ℝ)^(1-J-3*ε)/lagCost J)) + B*(M:ℝ)^(-2:ℝ) := by
  filter_upwards [trial_prob hm ha hs htilt hJ hJ' hη hδ hε hslack,trial_mismatch_small]
    with M h hl K B hB
  have hrow : iIndepFun (trialRow K M) gaussianBlockMeasure :=
    gaussianDegreeBlockCoefficients_indep _ _ (trial_disjoint K M)
  have hp := independent_all_miss hrow (ν := gaussianBilateralMeasure)
    (fun _ => gaussianDegreeBlockCoefficients_preserving _ _ _) B (trialSuccess K M m c η)
    (trialSuccess_meas _ _ _ _ _) (h K)
  rw [← gaussianBlockOriginal_preserving.measureReal_preimage (trialBelow_meas _ _ _).nullMeasurableSet]
  apply (measureReal_mono (miss_subset hm hB)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add hp
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range B) (fun j _ => hl K j)

end KacChapterSeven
