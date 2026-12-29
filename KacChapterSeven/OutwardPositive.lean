import KacChapterSeven.OutwardBody

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem selected_positive_bound : ∀ᵐ u ∂outP, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ n : ℕ, height k ≤ n → u ∈ safeBefore k n →
      normalizedRootCount u (Icc 0 1) n ≤ ε := by
  filter_upwards [selected_body_count,outward_near_root] with u hu hv
  intro ε hε
  filter_upwards [hu,hv,sample_budget hε] with k hk hk' he
  intro n hn hs
  let P := kacPolynomial u n
  have hsub : Icc (0:ℝ) 1 ⊆ Icc 0 (nearCut k) ∪ Icc (nearCut k) 1 := by
    intro z hz
    rcases le_total z (nearCut k) with h|h
    · exact Or.inl ⟨hz.1,h⟩
    · exact Or.inr ⟨h,hz.2⟩
  have hcount := (realRootCount_mono P hsub).trans ((realRootCount_union_le _ _ _).trans
    (Nat.add_le_add (hk n hn hs) (hk' n hn hs)))
  have hlog : scale k ≤ Real.log n := by
    simpa [height] using Real.log_le_log (height_pos k) hn
  have hp := (zero_lt_one.trans_le (scale_one_le k)).trans_le hlog
  rw [normalizedRootCount,div_le_iff₀ hp]
  apply le_trans _ (he.trans (mul_le_mul_of_nonneg_left hlog hε.le))
  exact_mod_cast hcount

/-- On one and the same sequence of degrees, the exterior is empty
and the normalized root count on the positive half of the unit interval vanishes. -/
theorem outward_positive_exterior :
    ∀ᵐ u ∂outP, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      realRootCount (kacPolynomial u n) {y | 1 < |y|} = 0 ∧
      normalizedRootCount u (Icc 0 1) n ≤ ε := by
  filter_upwards [selected_positive_bound,outward_selections] with u hu hw
  intro ε hε
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨k,⟨n,hn,hs,hx⟩,hk,hn'⟩ := (hw.and_eventually ((hu ε hε).and
    (height_tendsto.eventually (eventually_ge_atTop (N:ℝ))))).exists
  exact ⟨n,Nat.cast_le.mp (hn'.trans hn),hx,hk n hn hs⟩

theorem outward_positive_liminf :
    ∀ᵐ u ∂outP, liminf (normalizedRootCount u (Icc 0 1)) atTop = 0 := by
  filter_upwards [outward_positive_exterior] with u hu
  let F := normalizedRootCount u (Icc 0 1)
  have hlow : IsBoundedUnder (· ≥ ·) atTop F :=
    ⟨0,show ∀ᶠ n in atTop, 0 ≤ F n from Eventually.of_forall (normalizedRootCount_nonneg u _ )⟩
  have hf (ε : ℝ) (h : 0 < ε) : ∃ᶠ n in atTop, F n ≤ ε := (hu ε h).mono fun _ hn => hn.2
  exact le_antisymm (le_of_forall_pos_le_add (fun ε h => by
    rw [zero_add]
    exact liminf_le_of_frequently_le (hf ε h) hlow))
    (le_liminf_of_le (IsCoboundedUnder.of_frequently_le (hf 1 zero_lt_one))
      (Eventually.of_forall (normalizedRootCount_nonneg u _)))

end KacChapterSeven
