import KacChapterSeven.Overtaking

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def winnerChange (N M : ℕ) (p : ℝ) := ⋃ j ∈ Finset.range M,
  raceWin (Finset.range N) (geoRate p) j \ raceWin (Finset.range N) (geoRate (p/gridStretch)) j

theorem winnerChange_meas (N M : ℕ) (p : ℝ) : MeasurableSet (winnerChange N M p) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (raceWin_meas _ _ _).diff (raceWin_meas _ _ _)

theorem winner_drop {p w W : ℝ} (hp : 0 < p) (hw : 0 < w) (hW : 0 < W) (h : p*W ≤ 1) :
    p*(switchSlack*w^2-switchSlack^2*w^3) ≤ w/W - w/W/(1+switchSlack*w) := by
  have hs : 0 < switchSlack := by norm_num [switchSlack]
  have hv : p*w ≤ w/W := (le_div_iff₀ hW).mpr (by
    linarith only [mul_le_mul_of_nonneg_right h hw.le])
  calc
    _ ≤ p*w*(switchSlack*w/(1+switchSlack*w)) := by
      rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [show 0 < p*switchSlack^3*w^4 by positivity]
    _ ≤ w/W*(switchSlack*w/(1+switchSlack*w)) := by gcongr
    _ = _ := by field_simp; ring

theorem winner_change_sum {p : ℝ} (hp : 0 < p) (hp' : p < 1) {N M : ℕ}
    (hMN : M+M ≤ N) (hm : 10^11 ≤ (M:ℝ)*p) :
    p*(switchSlack*(∑ i ∈ Finset.range M, geoRate p i^2) -
      switchSlack^2*(∑ i ∈ Finset.range M, geoRate p i^3)) ≤
      clocks.real (winnerChange N M p) := by
  let s := Finset.range N
  let w := geoRate p
  let v := geoRate (p/gridStretch)
  let E (j : ℕ) := raceWin s w j \ raceWin s v j
  have hw := geo_pos hp'
  have hd : (Finset.range M : Set ℕ).PairwiseDisjoint E := by
    intro i hi j hj hij
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    exact (win_disjoint s hw (Finset.mem_range.mpr (by omega : i < N))
      (Finset.mem_range.mpr (by omega : j < N)) hij).mono diff_subset diff_subset
  change _ ≤ clocks.real (⋃ j ∈ Finset.range M, E j)
  rw [measureReal_biUnion_finset hd (fun _ _ =>
    (raceWin_meas _ _ _).diff (raceWin_meas _ _ _)),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hjn : j < N := by omega
  have hrate : 10^11 ≤ ((N-j:ℕ):ℝ)*p := hm.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : M ≤ N-j)) hp.le)
  have h₁ : clocks.real (raceWin s w j) ≤
      clocks.real (raceWin s w j ∩ raceWin s v j) + clocks.real (E j) := by
    apply le_trans _ (measureReal_union_le _ _)
    exact measureReal_mono (fun x hx => by
      by_cases h : x ∈ raceWin s v j
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩)
  have h₂ := joint_winner_geo hp hp' hjn hrate
  have h₃ : 0 < rateSum p N := race_sum_pos hw (Finset.mem_range.mpr hjn)
  apply (winner_drop hp (hw j) h₃ (rate_upper hp' N)).trans
  rw [win_prob hw (Finset.mem_range.mpr hjn)] at h₁
  exact sub_le_iff_le_add'.mpr (h₁.trans (add_le_add h₂ le_rfl))

end KacChapterSeven
