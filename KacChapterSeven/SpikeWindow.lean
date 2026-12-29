import KacChapterSeven.QuietPrefix

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def trials (k : ℕ) := ⌊scale k * height k / (1024 * errorConstant)⌋₊
def markSize (k : ℕ) := height k / 64

theorem trials_bounds :
    ∀ᶠ k in atTop, scale k * height k / (2048 * errorConstant) ≤ (trials k:ℝ) ∧
        (trials k:ℝ) ≤ scale k * height k / (1024 * errorConstant) ∧
        (trials k:ℝ) * (2*scale k)^2 ≤ markSize k ^ 2 / 8 := by
  have hc := errorConstant_pos
  filter_upwards [height_tendsto.eventually (eventually_ge_atTop (2048*errorConstant)),
    scale_tendsto.eventually ((Real.tendsto_exp_div_pow_atTop 3).eventually
      (eventually_ge_atTop (128/errorConstant)))] with k hk hs
  have ha := scale_one_le k
  have hp := zero_lt_one.trans_le ha
  have hb := height_pos k
  unfold trials markSize
  have hf := Nat.floor_le (by positivity : 0 ≤ scale k * height k / (1024*errorConstant))
  refine ⟨?_,hf,?_⟩
  · have h2 : 2 ≤ scale k * height k / (1024*errorConstant) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hk,mul_le_mul_of_nonneg_right ha hb.le]
    have he : scale k * height k / (2048*errorConstant) =
        (scale k * height k / (1024*errorConstant))/2 := by ring
    rw [he]
    linarith only [h2,Nat.lt_floor_add_one (scale k * height k / (1024*errorConstant))]
  · apply (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans
    change 128/errorConstant ≤ height k/scale k^3 at hs
    rw [div_le_div_iff₀ hc (by positivity)] at hs
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs hb.le]

theorem quiet_probability : ∀ᶠ k in atTop, ∀ m ≤ trials k,
    outP.real (quiet m (markSize k))ᶜ ≤ 1/2 := by
  have hc := errorConstant_pos
  filter_upwards [trials_bounds,scale_tendsto.eventually (eventually_ge_atTop 16000)] with k hk ha
  intro m hm
  have hb := height_pos k
  have hp := zero_lt_one.trans_le (scale_one_le k)
  have ht : 0 < markSize k := by unfold markSize; positivity
  obtain ⟨f,hf,hf',h0,herr⟩ := outward_approximation ha
  have he : m * (∫ x, |x - f x| ∂outwardLaw) ≤ markSize k / 8 := by
    apply (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg m)).trans
    apply (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hm).trans hk.2.1) (by positivity : 0 ≤ errorConstant / scale k)).trans
    unfold markSize
    field_simp
    linarith
  have hq {σ : ℝ} (hs : |σ| = 1) := centered_tail hf hf' h0 m ht
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)).trans hk.2.2) hs
  letI := outP_probability
  apply (measureReal_mono (quiet_cover f m (markSize k))).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (debris_tail hf hf' m ht he)
    ((measureReal_union_le _ _).trans (add_le_add (hq (by norm_num : |(1:ℝ)| = 1))
      (hq (by norm_num : |(-1:ℝ)| = 1))))).trans
  norm_num

end KacChapterSeven
