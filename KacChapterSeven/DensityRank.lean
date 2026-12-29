import KacChapterSeven.DensityWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def densityRanks (r₀ n : ℕ) := Finset.Icc r₀ (n+1)

def densityRank (m : Path) (r₀ n : ℕ) :=
  thresholdCharge (densityRanks r₀ n) (densityEvent m n)

variable {m : Path} {n l r₀ N r : ℕ} {w : MarkTable}

theorem densityRank_good (hm : ∀ i, 2 ≤ m i) (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ r)
    (ht : densityRank m r₀ n w l < r) {u : ℝ} (hu : 0 ≤ u) :
    ((occupied (initialSites m n l u) w).card:ℝ) ≤ 2*(r:ℝ)^2*(1+u) := by
  apply density_good hm (hr₀.trans hr) _ hu
  intro h
  obtain ⟨k,_,hh⟩ := mem_iUnion₂.mp h
  change (r:ℝ)^2*(k+1) ≤ ((occupied (initialSites m n l k) w).card:ℝ) at hh
  have hc : (occupied (initialSites m n l k) w).card ≤ n+1 := by
    unfold occupied initialSites layerSites
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr₀.trans hr
  have hh' : r ≤ n+1 := by
    apply le_trans _ hc
    apply (Nat.cast_le (α:=ℝ)).mp
    refine le_trans ?_ hh
    nlinarith [mul_nonneg (sq_nonneg (r:ℝ)) (Nat.cast_nonneg (α:=ℝ) k)]
  exact ht.not_ge (thresholdCharge_ge (Finset.mem_Icc.mpr ⟨hr,hh'⟩) h)

theorem densityRank_sum {Y : MarkTable → ℝ}
    (h : ControlsThresholds (Finset.range N) (densityRanks r₀ n) densityPrice
      (densityEvent m n) Y) (w : MarkTable) :
    (∑ l ∈ Finset.range N, densityPrice (densityRank m r₀ n w l)) ≤ Y w := by
  classical
  let q := densityRank m r₀ n w
  let I := (Finset.range N).filter fun i => q i ≠ 0
  have hg : I ⊆ Finset.range N := Finset.filter_subset _ _
  have hh (i) (hi : i ∈ I) :
      q i ∈ densityRanks r₀ n ∧ w ∈ densityEvent m n (i,q i) := by
    let J := (densityRanks r₀ n).filter fun r => w ∈ densityEvent m n (i,r)
    have hj : J.Nonempty := by
      by_contra! he
      apply (Finset.mem_filter.mp hi).2
      change J.sup id = 0
      simp [he]
    obtain ⟨r,hr,he⟩ := Finset.exists_mem_eq_sup J hj id
    have hq : q i = r := he
    rw [hq]
    exact Finset.mem_filter.mp hr
  have he : (∑ i ∈ I, densityPrice (q i)) = ∑ i ∈ Finset.range N, densityPrice (q i) :=
    Finset.sum_subset hg (fun i hi hn => by
      have hz : q i = 0 := by_contradiction fun he => hn (Finset.mem_filter.mpr ⟨hi,he⟩)
      simp [hz,densityPrice])
  exact he.symm.trans_le (h w I hg q hh)

end KacChapterSeven
