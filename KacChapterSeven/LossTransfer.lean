import KacChapterSeven.SpacingTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def distanceCost (τ x y : ℝ) := max 0 (Real.log (τ/|x-y|))

theorem distanceCost_site {w : ℝ} (hw : 0 < w) (τ : ℝ) (p q : MarkIndex) :
    distanceCost τ (sitePosition w p) (sitePosition w q) = siteLoss w τ p.2 q.2 := by
  unfold distanceCost sitePosition siteLoss
  split_ifs with he
  · simp [he]
  rw [←sub_div,abs_div,abs_of_pos hw,div_div_eq_mul_div]

theorem distanceCost_large {x y τ H : ℝ} (h : x ≠ y)
    (hd : Real.exp H* |x-y| ≤ τ) : H ≤ distanceCost τ x y := by
  have he : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr h)
  have ht := (le_div_iff₀ he).mpr hd
  exact le_max_of_le_right ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le ht)).mpr ht)

def SeparatedCost (S : Finset ℝ) (τ H : ℝ) :=
  ∀ x ∈ S, (∑ y ∈ S, distanceCost τ x y) < H

theorem separated_of_spacing {w τ H : ℝ} {S : Finset MarkIndex} {z : MarkTable}
    (hw : 0 < w) (he : z ∉ spacingFailure w τ H S) {U : Finset ℝ}
    (hu : U ⊆ (occupied S z).image (sitePosition w)) : SeparatedCost U τ H := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hu hx)
  have h : crowdLoss w τ (occupied S z) p < H := lt_of_not_ge (fun h => he ⟨p,hp,h⟩)
  have hn (y) : 0 ≤ distanceCost τ (sitePosition w p) y := le_max_left _ _
  refine lt_of_le_of_lt ((Finset.sum_le_sum_of_subset_of_nonneg hu
    (fun y _ _ => hn y)).trans ((Finset.sum_image_le_of_nonneg (fun y _ => hn y)).trans ?_)) h
  simp only [distanceCost_site hw,crowdLoss,le_refl]

variable {S : Finset ℝ} {X H τ δ : ℝ}

theorem SeparatedCost.spacing (h : SeparatedCost S (4*(1+X)) H)
    (hx : 0 ≤ X) (hh : 0 ≤ H) (hs : ∀ x ∈ S, x ∈ Icc 0 X) :
    SpacingBudget S X H := by
  refine ⟨hx,hh,hs,?_⟩
  intro x hm
  refine le_trans ?_ (h x hm).le
  exact (Finset.sum_le_sum (s:=S.erase x) (fun y _ => (le_max_right (0:ℝ)
    (pitchLoss X x y)))).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun _ _ _ => le_max_left _ _))

theorem SeparatedCost.spaced (h : SeparatedCost S τ H) (hd : Real.exp H*δ ≤ τ) :
    SpacedSet S δ := by
  intro x hx y hy hxy
  by_contra! hh
  have he := distanceCost_large hxy ((mul_le_mul_of_nonneg_left hh (Real.exp_pos H).le).trans hd)
  exact (h x hx).not_ge (he.trans (Finset.single_le_sum
    (f:=distanceCost τ x) (fun _ _ => le_max_left _ _) hy))

end KacChapterSeven
