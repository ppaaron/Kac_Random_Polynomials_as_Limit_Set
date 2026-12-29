import KacChapterSeven.RestoreMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem markAmplitude_pos {w y : ℝ} (hw : 0 < w) (hy : 0 < y) : 0 < markAmplitude w y :=
  pow_pos (div_pos hw hy) _

theorem markAmplitude_anti {w x y : ℝ} (hw : 0 < w) (hx : 0 < x) (hy : x ≤ y) :
    markAmplitude w y ≤ markAmplitude w x :=
  pow_le_pow_left₀ (div_pos hw (hx.trans_le hy)).le (div_le_div_of_nonneg_left hw.le hx hy) _

theorem amplitude_ratio {w t : ℝ} (ht : 0 < t) {u : Path} (x : Path) (i : ℕ) :
    markAmplitude w (raceTime u i x) =
      markAmplitude w t * ratioTerm 3999 (u i*t) (x i) := by
  unfold markAmplitude raceTime ratioTerm
  rw [←mul_pow,div_div_eq_mul_div]
  congr 1
  field_simp

theorem injected_abs {p w σ : ℝ} {x u : Path} (hx : ∀ i, 0 < x i)
    (hu : ∀ i, |u i|=1) (hw : 0 < w) (hp : p < 1) (hσ : |σ|=1) (j i : ℕ) :
    |injected w (x,u) i * (σ*markPoint p)^i| ≤
      markAmplitude w (raceTime (geoRate p) j x) * runner 3999 (geoRate p) j i x := by
  have hj : 0 < raceTime (geoRate p) j x := div_pos (hx _) (geo_pos hp _)
  have hi : 0 < raceTime (geoRate p) i x := div_pos (hx _) (geo_pos hp _)
  rw [runner,← amplitude_ratio hj]
  by_cases h : x i ≤ w
  · rw [injected_term _ _ _ _ _ _ h,abs_mul,abs_mul,hu,abs_pow,hσ,one_pow,
      one_mul,one_mul,abs_of_pos (markAmplitude_pos hw hi)]
  · rw [injected,if_neg h,zero_mul,abs_zero]
    exact (markAmplitude_pos hw hi).le

theorem clock_le_time {p : ℝ} (hp : 0 < p) (hp' : p < 1) {x : Path}
    (hx : ∀ i, 0 < x i) (j : ℕ) : x j ≤ raceTime (geoRate p) j x :=
  (le_div_iff₀ (geo_pos hp' j)).mpr (mul_le_of_le_one_right (hx j).le
    (pow_le_one₀ (sub_pos.mpr hp').le (sub_le_self _ hp.le)))

end KacChapterSeven
