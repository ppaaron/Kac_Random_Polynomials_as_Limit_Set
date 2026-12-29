import KacChapterSeven.ErrorSetup

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def layerPop (m : Path) (i l r : ℕ) :=
  Real.exp (10*Real.log r + 2*layerGap m i l)

def sampledTable (L : ℝ) (n : ℕ) (z : GapWorld) :=
  gapSplice L (gapTrim n) n z

def activeLayer (L : ℝ) (n l : ℕ) (z : GapWorld) :=
  occupied (layerSites l (Finset.range (n+1))) (sampledTable L n z)

theorem activeLayer_mem {p : MarkIndex} {L : ℝ} {n l : ℕ} {z : GapWorld} :
    p ∈ activeLayer L n l z ↔
      p.1 = l ∧ p.2 ≤ n ∧ flagAt p (sampledTable L n z) = 1 := by
  rw [activeLayer,occupied,Finset.mem_filter,layerSites_mem,Finset.mem_range,Nat.lt_succ_iff,and_assoc]

theorem activeLayer_card (L : ℝ) (n l : ℕ) (z : GapWorld) :
    (activeLayer L n l z).card ≤ n+1 :=
  Finset.card_filter_le _ _ |>.trans (Finset.card_image_le.trans_eq (Finset.card_range _))

theorem layerGap_nn (m : Path) (i l : ℕ) : 0 ≤ layerGap m i l := abs_nonneg _

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.population (hl : l < groupCutoff L n)
    (hf : allowanceF m L r₀ n i z < r) {u : ℝ} (hu : 0 ≤ u) :
    ((occupied (initialSites m n l u) z.2).card:ℝ) ≤
      Real.exp (3*Real.log r + layerGap m i l)*(1+u) := by
  have hk := layerGap_nn m i l
  by_cases hd : |(i:ℝ)-l| ≤ nearbyDepth r
  · refine (near_density_bound h.scales h.base h.rank hl hf hd hu).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hr : (0:ℝ) < r := by linarith [h.size.r_ge]
    rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_mul (by norm_num)
      (by positivity),Real.log_pow,Nat.cast_ofNat,Real.log_exp]
    linarith only [h.size.level,hk,Real.log_two_lt_d9]
  have he := h.gap_le l
  refine (far_density_bound h.scales h.base h.rank hl hf
    (by linarith : (nearbyDepth r:ℝ) ≤ layerGap m i l) (by linarith) hu).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [h.size.level])) (by positivity)

theorem ErrorSetup.count_cost (l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (3*Real.log r + layerGap m i l) *
       (1 + m i * ((1+windowWidth M r L)*t)/m l) ≤ layerPop m i l r * Real.exp t := by
  let Y := windowWidth M r L
  have hw : 1 ≤ 1+Y := by unfold Y; linarith [h.width.1]
  have hr : m i/m l ≤ Real.exp (layerGap m i l) := by
    rw [←Real.log_le_log_iff (div_pos (h.positive _) (h.positive _)) (Real.exp_pos _),
      Real.log_div (h.positive _).ne' (h.positive _).ne',Real.log_exp,←neg_sub]
    exact neg_le_abs _
  have hs : 1 ≤ Real.exp (layerGap m i l) := Real.one_le_exp_iff.mpr (layerGap_nn _ _ _)
  have hy : 1+Y ≤ Real.exp (2*Real.log r) :=
    (Real.log_le_iff_le_exp (by linarith)).mp h.log_width
  have hv := mul_le_mul hr hy (by linarith) (Real.exp_pos _).le
  rw [←Real.exp_add] at hv
  have hh := mul_le_mul hv (show t ≤ Real.exp t by linarith [Real.add_one_le_exp t])
    ht (Real.exp_pos _).le
  have hc : 1 ≤ Real.exp (layerGap m i l+2*Real.log r)*Real.exp t := by
    rw [←Real.exp_add,Real.one_le_exp_iff]
    linarith only [ht,h.size.level,layerGap_nn m i l]
  rw [show m i*((1+windowWidth M r L)*t)/m l = m i/m l*(1+Y)*t by unfold Y; ring]
  refine (mul_le_mul_of_nonneg_left (show 1+m i/m l*(1+Y)*t ≤
    Real.exp 1*(Real.exp (layerGap m i l+2*Real.log r)*Real.exp t) by
      linarith only [hh,hc,mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le
        (zero_le_one.trans hc)]) (Real.exp_pos _).le).trans ?_
  unfold layerPop
  simp only [←Real.exp_add,Real.exp_le_exp]
  linarith only [h.size.level]

end KacChapterSeven
