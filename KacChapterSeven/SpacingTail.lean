import KacChapterSeven.SiteBox

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def crowdLoss (w τ : ℝ) (S : Finset MarkIndex) (p : MarkIndex) :=
  ∑ q ∈ S, siteLoss w τ p.2 q.2

def spacingFailure (w τ H : ℝ) (S : Finset MarkIndex) :=
  {z : MarkTable | ∃ p ∈ occupied S z, H ≤ crowdLoss w τ (occupied S z) p}

theorem spacingFailure_uses (w τ H : ℝ) (S : Finset MarkIndex) :
    UsesFlags S (spacingFailure w τ H S) := by
  intro z x h
  simp only [spacingFailure,mem_setOf_eq,occupied_eq h]

theorem spacing_tail {w X τ : ℝ} {I : Finset ℕ} {m : Path} (hm : ∀ i, 2 ≤ m i)
    (hw : 1 ≤ w) (hx : 0 ≤ X) (ht : 0 < τ) (H : ℝ) :
    (tableLaw m).real (spacingFailure w τ H (siteBox w X I)) ≤
      ((1+X)*siteIntensity m w I) *
        Real.exp (-1/2*H+4*√(τ*(1+X))*siteIntensity m w I) := by
  letI := table_probability hm
  let S := siteBox w X I
  let B := Real.exp (-1/2*H+4*√(τ*(1+X))*siteIntensity m w I)
  let E (p : MarkIndex) := {z | flagAt p z = 1} ∩
    {z | H ≤ crowdLoss w τ (occupied S z) p}
  have he : spacingFailure w τ H S ⊆ ⋃ p ∈ S, E p := by
    rintro z ⟨p,hp,h⟩
    exact mem_iUnion₂.mpr ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,h⟩
  have h (p) (hp : p ∈ S) : (tableLaw m).real (E p) ≤ 1/m p.1 * B := by
    have hv := occupied_at_tail hm S hp (c:=fun j => siteLoss w τ p.2 j.2)
      (by simp [siteLoss]) H
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one
      (by linarith [hm p.1])))
    exact Real.exp_le_exp.mpr (add_le_add_right (siteBox_premium hm hw hx ht hp) _)
  refine ((measureReal_mono he (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le S E)).trans ((Finset.sum_le_sum h).trans ?_)
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (siteBox_mass hm hw hx I) (Real.exp_pos _).le

theorem crowdLoss_mono {S U : Finset MarkIndex} (w τ : ℝ) (p : MarkIndex) (h : U ⊆ S) :
    crowdLoss w τ U p ≤ crowdLoss w τ S p :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => siteLoss_nonneg _ _ _ _)

end KacChapterSeven
