import KacChapterSeven.LayerCut

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem drift_bound {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (x : ℝ) : |truncatedMean m b (layerCut m x)| * √x ≤ 40 * scaleSD m b x := by
  have hm := all_scales hp (by linarith)
  unfold scaleSD
  generalize hr : layerCut m x = r
  let k := clusterIndex r
  obtain ⟨hl,hu⟩ := cluster_bounds r
  change firstLayer k ≤ r at hl
  change r < firstLayer (k+1) at hu
  rcases hl.eq_or_lt with he | h
  · rw [← he,truncatedMean_zero hp hm,abs_zero,zero_mul]
    exact mul_nonneg (by norm_num) (prefixSD_pos hm _ _).le
  obtain _ | i := r
  · omega
  rw [firstLayer] at hu
  have hl' : firstLayer k ≤ i := by omega
  have hu' : i < firstLayer k+(k+1) := by omega
  have hi : 0 < m i := by linarith [hm i]
  have ht := layerCut_upper hp hL x
  rw [hr,consecutive_scale hp hl' hu'] at ht
  have hs : √x ≤ √(m i) * 20 := by
    apply (Real.sqrt_le_sqrt ht.le).trans
    rw [Real.sqrt_mul hi.le]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [q_le]⟩) (Real.sqrt_nonneg _)
  have hb := (amplitude_after hp hL i).1
  apply (mul_le_mul (drift_step hp hL hl' hu').2 hs (Real.sqrt_nonneg _)
    (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hi.le)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ √(m i)*20)).trans
  exact le_of_eq (by field_simp; rw [Real.sq_sqrt hi.le]; ring)

theorem scale_amplitude_sum {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (x : ℝ) :
    ∑ i ∈ Finset.range (layerCut m x), |b i| ≤ 2 * scaleSD m b x * √x := by
  have hm := all_scales hp (by linarith)
  have hs := scaleSD_pos hm b x
  suffices ∀ r ≤ layerCut m x,
      ∑ i ∈ Finset.range r, |b i| ≤ 2 * scaleSD m b x * √x from this _ le_rfl
  have haux : ∀ r, r < layerCut m x →
      ∑ i ∈ Finset.range (r+1), |b i| ≤ 2 * scaleSD m b x * √(m r) := by
    intro r
    induction r with
    | zero =>
      intro h
      rw [Finset.sum_range_one]
      exact (prefix_amplitude hm b h).trans (by
        change scaleSD m b x * √(m 0) ≤ _
        linarith only [mul_nonneg hs.le (Real.sqrt_nonneg (m 0))])
    | succ r ih =>
      intro h
      have h' := mark_scale_later hp hL r 1
      rw [pow_one] at h'
      have hj : 0 < m r := by linarith [hm r]
      have hd : 2*√(m r) ≤ √(m (r+1)) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow,Real.sq_sqrt hj.le]
        linarith
      rw [Finset.sum_range_succ]
      apply (add_le_add (ih (by omega)) (prefix_amplitude hm b h)).trans
      change _ + scaleSD m b x * √(m (r+1)) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hd hs.le]
  rintro (_|r) hr
  · rw [Finset.sum_range_zero]
    positivity
  exact (haux r hr).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ((lt_layerCut hp hL).mp hr)) (by positivity))

end KacChapterSeven
