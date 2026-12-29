import KacChapterSeven.KernelBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

theorem tail_penalty {g u t L x J R : ℝ}
    (hL : 10^6 ≤ L) (hx : 1 ≤ x) (hu : u ≤ x)
    (hg : 100*g ≤ x) (ht : 100*20*t ≤ L*x) (hj : 100*J ≤ L*x) (hr : 100*R ≤ L*x) :
    2*L*g + 2 + (-(L*x/6)) ≤ -(J+R) - (20*t+4*g+2*u) := by
  have hp : 0 ≤ L := by linarith only [hL]
  linarith only [hx,hu,hg,ht,hj,hr,mul_le_mul_of_nonneg_left hg hp,
    mul_le_mul_of_nonneg_right hL (zero_le_one.trans hx)]

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.large_width :
    100000*Real.log r ≤ windowWidth M r L ∧ 100000*(r:ℝ) ≤ L*windowWidth M r L := by
  have hv := (h.size.width h.scale.large).1
  have hl : 0 < L := by linarith [h.big]
  constructor
  · linarith only [hv,show 0 ≤ (r:ℝ)/L by positivity]
  have he := mul_le_mul_of_nonneg_left hv hl.le
  rw [←mul_assoc,mul_comm L 100000,mul_assoc,mul_add L,mul_div_cancel₀ _ hl.ne'] at he
  linarith only [he,mul_nonneg hl.le (Real.log_natCast_nonneg r)]

theorem ErrorSetup.short_le (p : MarkIndex) :
    shortCoord (m i) (windowWidth M r L) p ≤ sitePosition (m i) p :=
  div_le_self (position_nn (h.positive i) p) (by linarith only [h.width.1])

theorem ErrorSetup.tail_cost {p : MarkIndex} {J R : ℝ} {d e : ℕ}
    (a : LayerPolicy M r d e L J)
    (hg : 100*layerGap m i p.1 ≤ sitePosition (m i) p)
    (hx : windowWidth M r L ≤ sitePosition (m i) p) (hr : R ≤ r) :
    2*L*layerGap m i p.1+2 + (-(L*sitePosition (m i) p/6)) ≤
      -(J+R)-sitePenalty m i r (windowWidth M r L) p := by
  have hp : 0 ≤ L := by linarith only [h.big]
  have hu := h.width.1.trans hx
  have ht := h.large_width.1.trans hx
  refine tail_penalty h.big hu (h.short_le p) hg ?_ ?_ ?_
  · linarith only [ht,h.size.level,mul_le_mul_of_nonneg_right h.big (zero_le_one.trans hu)]
  · linarith only [a.wide,mul_le_mul_of_nonneg_left ht hp,
      mul_nonneg hp (Real.log_natCast_nonneg r)]
  linarith only [hr,h.large_width.2,mul_le_mul_of_nonneg_left hx hp,h.size.r_ge]

theorem ErrorSetup.short_cost {p : MarkIndex} {J : ℝ} {d e : ℕ}
    (a : LayerPolicy M r d e L J) (he : e < nearbyDepth r) (hl : i+e < p.1)
    (hx : 1000*(layerGap m i p.1+M) ≤ sitePosition (m i) p) :
    2*L*layerGap m i p.1+2 + (-(L*sitePosition (m i) p/6)) ≤
      -(J+0)-sitePenalty m i r (windowWidth M r L) p := by
  have hp : 0 ≤ L := by linarith only [h.big]
  have ha := Nat.cast_le (α:=ℝ) |>.mpr hl
  rw [Nat.cast_succ,Nat.cast_add] at ha
  have hg : 2*((e:ℝ)+1) ≤ layerGap m i p.1 := by
    linarith only [h.gap_le p.1,ha,neg_le_abs ((i:ℝ)-p.1)]
  have hm := Nat.cast_nonneg (α:=ℝ) M
  have hn := Nat.cast_nonneg (α:=ℝ) e
  have hu : 100 ≤ sitePosition (m i) p := by linarith only [hx,hg,hm,hn]
  obtain ⟨_,ht,hj⟩ := a.short he
  refine tail_penalty h.big (by linarith only [hu]) (h.short_le p)
    (by linarith only [hx,hg,hm,hn]) ?_ ?_ ?_
  · linarith only [ht,mul_le_mul_of_nonneg_left hu hp]
  · linarith only [hj,mul_le_mul_of_nonneg_left (show 100*((M:ℝ)+e+1) ≤ sitePosition (m i) p
      by linarith only [hx,hg,hm,hn]) hp]
  linarith only [mul_nonneg hp (position_nn (h.positive i) p)]

end KacChapterSeven
