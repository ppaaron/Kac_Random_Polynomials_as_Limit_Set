import KacChapterSeven.GroupCap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def residualFailure (m : Path) (L ε : ℝ) (M n : ℕ) :=
  {x : Path | gapCount L n x + cappedGroups m L M n x + ε*Real.log n < inwardCap x n}

theorem residual_cover {m b : Path} {L ε ρ : ℝ} {M : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hM : 0 < M)
    (hr : 0 < ρ) (hρ : ρ ≤ 1) (he : 3*ρ ≤ ε) :
    ∀ᶠ n : ℕ in atTop, residualFailure m L ε M n ⊆ endBoth n ρ ∪
      sliceExcess (boundaryAnnuli L ρ n) n 1 ρ ∪ sliceExcess (boundaryAnnuli L ρ n) n (-1) ρ := by
  filter_upwards [side_interior_upper hp hL hM hr hρ] with n hn x hx
  by_contra h
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := (not_or.mp h).imp_left not_or.mp
  have hu : sideRoots x n 1 (endRegions n) + sideRoots x n (-1) (endRegions n) ≤
      ρ*Real.log n := le_of_not_gt h₀
  have ht := Real.log_natCast_nonneg n
  have ha : 0 ≤ gapCount L n x + ε*Real.log n :=
    add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (by linarith) ht)
  change gapCount L n x + cappedGroups m L M n x + ε*Real.log n < inwardCap x n at hx
  apply hx.not_ge
  rw [add_right_comm]
  apply cappedGroups_upper m L M n x ha
  unfold gapCount
  linarith only [inner_split x n,hu,hn x 1 h₁, hn x (-1) h₂, mul_le_mul_of_nonneg_right he ht]

theorem residual_tail {m b : Path} {L ε : ℝ} {M : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (iidCoefficientMeasure (inwardLaw m b)).real
      (residualFailure m L ε M n) ≤ 3*(n:ℝ)^(-4:ℝ) := by
  let ρ := min (ε/3) 1
  have hr : 0 < ρ := lt_min (by positivity) zero_lt_one
  have ht : 3*ρ ≤ ε := by linarith only [show ρ ≤ ε/3 from min_le_left _ _]
  letI := (inward_heavy hp hL).1
  obtain ⟨δ,hδ,hs⟩ := short_annuli_tail hp hL hr (by norm_num : (0:ℝ)<4)
  filter_upwards [residual_cover hp hL hM hr (min_le_right _ _) ht,
    end_regions_tail hp hL hr (by norm_num : (0:ℝ)<4),boundary_budget hL hδ ρ,
    hs,eventually_ge_atTop 3] with n hc hu hb ha hn
  have h₀ := (measureReal_mono (μ:=iidCoefficientMeasure (inwardLaw m b))
    (subset_union_left (s:=endBoth n ρ))).trans hu
  have h₁ (σ : ℝ) (hσ : |σ| = 1) :=
    (measureReal_mono (slice_short hr hn (boundary_valid L ρ n) hb σ)).trans
      (ha (fun _ => σ) (fun _ => hσ))
  refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h₀ (h₁ 1 (by norm_num))))
      (h₁ (-1) (by norm_num))).trans_eq (by ring)))

end KacChapterSeven
