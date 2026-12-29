import KacChapterSeven.GeometricRace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem mixed_sum {p q : ℝ} (hq : q < 1) {N j : ℕ} (hj : j ≤ N) :
    (∑ i ∈ Finset.range N, mixedRates (geoRate p) (geoRate q) j i) =
      rateSum p N + geoRate p j * (rateSum q (N-j) - rateSum p (N-j)) := by
  have he (k : ℕ) : mixedRates (geoRate p) (geoRate q) j (j+k) =
      geoRate p j * geoRate q k := by
    have hv : geoRate q (j+k) = geoRate q j * geoRate q k := pow_add _ _ _
    cases k with
    | zero => simp [mixedRates,geoRate]
    | succ k =>
      rw [mixedRates,if_neg (by omega),hv,←mul_assoc,div_mul_cancel₀ _ (geo_pos hq _).ne']
  have hu := Finset.sum_range_add (mixedRates (geoRate p) (geoRate q) j) j (N-j)
  have hh := Finset.sum_range_add (geoRate p) j (N-j)
  rw [Nat.add_sub_of_le hj] at hu hh
  have hl (i : ℕ) (hi : i ∈ Finset.range j) : mixedRates (geoRate p) (geoRate q) j i =
      geoRate p i := if_pos (Finset.mem_range.mp hi).le
  rw [hu,Finset.sum_congr rfl hl]
  simp_rw [he,←Finset.mul_sum]
  simp_rw [show ∀ k : ℕ, geoRate p (j+k) = geoRate p j * geoRate p k from
    fun k => pow_add _ _ _,←Finset.mul_sum] at hh
  unfold rateSum
  rw [hh]
  ring

theorem joint_winner_geo {p : ℝ} (hp : 0 < p) (hp' : p < 1) {N j : ℕ}
    (hj : j < N) (hn : 10^11 ≤ ((N-j:ℕ):ℝ)*p) :
    let s := Finset.range N
    let w := geoRate p
    let v := geoRate (p/gridStretch)
    clocks.real (raceWin s w j ∩ raceWin s v j) ≤
      w j / rateSum p N / (1 + switchSlack*w j) := by
  have hw := geo_pos hp'
  have hv := (div_lt_one (zero_lt_one.trans stretch_gt)).mpr (hp'.trans stretch_gt)
  have hz := joint_winner_le hw (geo_pos hv) (Finset.mem_range.mpr hj)
  rw [mixed_sum hv hj.le] at hz
  apply hz.trans
  rw [div_div]
  have hW : 0 < rateSum p N := race_sum_pos hw (Finset.mem_range.mpr hj)
  have hS : 0 < switchSlack := by norm_num [switchSlack]
  have hh : rateSum p N * switchSlack ≤ rateSum (p/gridStretch) (N-j)-rateSum p (N-j) := by
    have h₁ := mul_le_mul_of_nonneg_left (gap_rate hp hp' hn) hW.le
    have h₂ := mul_le_mul_of_nonneg_right (rate_upper hp' N) (show 0 ≤
        rateSum (p/gridStretch) (N-j)-rateSum p (N-j) from
      nonneg_of_mul_nonneg_right (hS.le.trans (gap_rate hp hp' hn)) hp)
    linarith only [h₁,h₂]
  have hj' := hw j
  exact div_le_div_of_nonneg_left hj'.le (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left hh hj'.le])

end KacChapterSeven
