import KacChapterSeven.MaskBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

structure LayerPolicy (M r d e : ℕ) (L J : ℝ) : Prop where
  depth : d ≤ nearbyDepth r
  top : e ≤ nearbyDepth r
  wide : J ≤ L*(110*Real.log r)
  lower : ∀ u : ℝ, (d:ℝ)+1 ≤ u → J + 20*Real.log r + 20*u + 10 ≤ L*u
  short : e < nearbyDepth r → groupPad M ≤ e ∧ 20*Real.log r ≤ L ∧ J ≤ L*(M+e+1)

variable {M r d e : ℕ} {L : ℝ}

theorem RateScale.narrow_L (h : RateScale r) (hl : ratePower r 10100 ≤ L) :
    10^6 * (r:ℝ) ≤ L := by
  have hv := h.step (by norm_num : (10000:ℝ)+1 ≤ 10100)
  rw [h.eq] at hv
  linarith only [hv,hl,h.r_ge]

theorem RateScale.thin_policy (h : RateScale r) (hl : ratePower r 10100 ≤ L)
    (hd : d ≤ nearbyDepth r) (he : e ≤ nearbyDepth r) (ha : groupPad M ≤ e) (hu : d ≤ M+e) :
    LayerPolicy M r d e L (L*((d:ℝ)+1/2)) := by
  have hh : 10^6*Real.log r ≤ L := by linarith only [h.narrow_L hl,h.r_big,h.level]
  have hp : 0 < L := by linarith only [hh,h.level]
  have hb : (d:ℝ) ≤ 101*Real.log r := (Nat.cast_le.mpr hd).trans h.deep
  refine ⟨hd,he,mul_le_mul_of_nonneg_left (by linarith only [hb,h.level]) hp.le,?_,?_⟩
  · intro u hv
    have h₁ : 100 ≤ L := by linarith only [hh,h.level]
    have ht := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hv)
    linarith only [ht,hv,hh,hb,h.level]
  intro _
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_add] at ht
  exact ⟨ha,by linarith only [hh,h.level],mul_le_mul_of_nonneg_left (by linarith) hp.le⟩

theorem RateScale.wide_policy (M : ℕ) (h : RateScale r) (hL : 10^6 ≤ L) :
    LayerPolicy M r (nearbyDepth r) (nearbyDepth r) L (L*(20*Real.log r)) := by
  have hp : 0 < L := by linarith
  refine ⟨le_rfl,le_rfl,mul_le_mul_of_nonneg_left (by linarith [h.level]) hp.le,?_,
    fun he => (lt_irrefl _ he).elim⟩
  intro u hv
  unfold nearbyDepth at hv
  have hh : 100*Real.log r+1 ≤ u := by linarith only [hv,Nat.le_ceil (100*Real.log r)]
  have ht := mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ u-20*Real.log r by
    linarith only [hh,h.level])
  linarith only [ht,hh,h.level]

end KacChapterSeven
