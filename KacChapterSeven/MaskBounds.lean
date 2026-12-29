import KacChapterSeven.EarlyZero

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.near_dist (hl : l ∈ nearLayers i r) :
    |(i:ℝ)-l| ≤ nearbyDepth r ∧ layerGap m i l ≤ 420*Real.log r := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hl
  have hu : i ≤ l+nearbyDepth r := by omega
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hu
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hb
  rw [Nat.cast_add] at hv ht
  have he := h.near_gap (h.scale.near hl)
  unfold layerGap
  rw [he,abs_le,abs_le]
  constructor <;> constructor <;> linarith only [hv,ht,h.size.deep,h.size.level]

theorem ErrorSetup.floor_mask {p : MarkIndex} (hl : p.1 ∈ nearLayers i r)
    (hx : sitePosition (m i) p < siteFloor r) : earlyMask m M i p := by
  have hr : (1:ℝ) ≤ r := by linarith [h.size.r_ge]
  have hp : (0:ℝ) < r := zero_lt_one.trans_le hr
  have hw : 1/m i ≤ 1/(r:ℝ)^1000 := one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ hr (by decide : 1000 ≤ 10000)).trans (h.scale.powers h.par).1)
  have ht : 1/(r:ℝ)^1000+1/(r:ℝ)^1000 ≤ Real.exp (-800*Real.log r) := by
    rw [←add_div,←Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_div (by norm_num) (by positivity),Real.log_pow,Real.log_exp,
      Nat.cast_ofNat,one_add_one_eq_two]
    linarith only [h.size.level,Real.log_two_lt_d9]
  have he := h.lead (p:=p) ((add_le_add hx.le hw).trans ht)
  obtain ⟨hd,hg⟩ := h.near_dist hl
  have ha := (abs_le.mp hg).1
  have hm := h.size.M_le
  have hm' := Real.log_le_sub_one_of_pos (show (0:ℝ) < M by
    exact_mod_cast (show 0 < M by have := h.size.size; omega))
  exact ⟨by linarith only [he,ha,hm,hm',h.size.level],
    by linarith only [he,ha,hd,h.size.deep,h.size.level]⟩

theorem ErrorSetup.mask_base {e : ℕ} {p : MarkIndex} (he : groupPad M ≤ e)
    (hl : i+e < p.1) (hx : sitePosition (m i) p ≤ 1000*(layerGap m i p.1+M)) :
    earlyMask m M i p := by
  have hh : i+groupPad M ≤ p.1 := by omega
  have hb := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_add] at hb
  have hg := h.gap_le p.1
  have hu : 20*Real.log M ≤ layerGap m i p.1 := by
    unfold groupPad at hb
    linarith only [hb,hg,neg_le_abs ((i:ℝ)-p.1),Nat.le_ceil (10*Real.log M)]
  have hm := pad_min h.size.size
  have hf : Real.log M ≤ layerGap m i p.1/4 := by linarith only [hu,hm]
  exact h.after_mask (by omega) (by linarith only [hu,hm]) hf
    ((Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < M by have := h.size.size; omega) :
      (0:ℝ) < M)).mp hf) hx

theorem ErrorSetup.mask_far {p : MarkIndex} (hl : i+nearbyDepth r < p.1)
    (hx : sitePosition (m i) p ≤ 1000*(layerGap m i p.1+windowWidth M r L)) :
    earlyMask m M i p := by
  have hb := Nat.cast_le (α:=ℝ) |>.mpr hl.le
  rw [Nat.cast_add] at hb
  unfold nearbyDepth at hb
  have hu : 200*Real.log r ≤ layerGap m i p.1 := by
    linarith only [hb,h.gap_le p.1,neg_le_abs ((i:ℝ)-p.1),Nat.le_ceil (100*Real.log r)]
  have hm := Real.log_le_sub_one_of_pos (show (0:ℝ) < M by
    exact_mod_cast (show 0 < M by have := h.size.size; omega))
  have hy := h.width.1
  refine h.after_mask (by omega) (by linarith only [hu,h.size.level])
    (by linarith only [hu,h.size.level,h.size.M_le,hm]) ?_ hx
  refine le_trans (le_add_of_nonneg_left zero_le_one) ((Real.log_le_iff_le_exp
    (by linarith : 0 < 1+windowWidth M r L)).mp ?_)
  linarith only [h.log_width,hu,h.size.level]

end KacChapterSeven
