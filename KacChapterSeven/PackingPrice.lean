import KacChapterSeven.SpacingPrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m b : Path} {X L : ℝ} {n k i r : ℕ}

theorem GroupScale.packing_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hx : 0 ≤ X) (hX : X ≤ (r:ℝ)^2) :
    (tableLaw m).real (jointFailure (m i) X (ratePower r (-10000000))
      (ratePower r 10100) (ratePower r 5000000) (nearLayers i r)) ≤ 2*flagPrice r := by
  have hm := all_scales hp (by linarith [g.large])
  have hw : 1 ≤ m i := by linarith [hm i]
  have hI := g.full_intensity hp h
  have hi := siteIntensity_nn hm (zero_le_one.trans hw) (nearLayers i r)
  have hy := h.add (rate_zero _).symm.le (hX.trans_eq (h.pow 2).symm)
    (by norm_num : (0:ℝ)+1 ≤ 20001) (by norm_num)
  have ht := rate_pos r (-10000000)
  refine (spacing_and_number hm hw hx ht ?_ ?_).trans (h.twin
    (rate_mono _ (by norm_num)) (rate_mono _ (by norm_num)) (rate_mono _ (by norm_num)))
  · have hh := rate_prod hy hI hi (by norm_num : (20001:ℝ)+4200000 ≤ 4300000)
    linarith only [hh,h.step (by norm_num : (4300000:ℝ)+1 ≤ 5000000),rate_pos r 5000000]
  have hs : √(ratePower r (-10000000)*(1+X)) ≤ ratePower r (-4500000) := by
    rw [Real.sqrt_le_iff]
    refine ⟨(rate_pos _ _).le,?_⟩
    rw [sq,rate_mul]
    exact rate_prod le_rfl hy (by positivity) (by norm_num)
  have hh := rate_prod hs hI hi (by norm_num : (-4500000:ℝ)+4200000 ≤ 0)
  linarith only [hh,h.step (by norm_num : (0:ℝ)+1 ≤ 10100),rate_pos r 10100]

theorem GroupScale.mesh_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hx : 0 ≤ X) (hX : X ≤ (r:ℝ)^2) :
    (tableLaw m).real (meshFailure (m i) X (ratePower r (-80000)) (i-gridDepth r))
      ≤ flagPrice r := by
  have hm := all_scales hp (by linarith [g.large])
  have hw : 0 < m i := by linarith [hm i]
  have hd := rate_pos r (-80000)
  have hs : 2 ≤ m i*ratePower r (-80000) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((h.pow 10000).le.trans
      (g.powers hp).1) hd.le)
    rw [rate_mul]
    exact (h.const (by norm_num)).trans (rate_mono r (by norm_num))
  refine (mesh_tail hm hw hd hs).trans ?_
  rw [g.back_ratio hp h.grid,show -(ratePower r (-80000)/2*Real.exp (4.1*gridDepth r))/4 =
    -(ratePower r (-80000)*Real.exp (4.1*gridDepth r))/8 by ring]
  refine h.consume (h.cells hx (hX.trans_eq (h.pow 2).symm) (by norm_num) (by norm_num)) ?_
  rw [ratePower,ratePower,←Real.exp_add,Real.exp_le_exp]
  unfold gridDepth
  linarith only [h.level,Nat.le_ceil (5*Real.log r)]

end KacChapterSeven
