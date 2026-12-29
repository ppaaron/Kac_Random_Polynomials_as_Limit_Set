import KacChapterSeven.LayerHeight

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

theorem pad_min {M : ℕ} (hm : 10^16 ≤ M) : 10 ≤ Real.log M := by
  have hh : (10:ℝ)^16 ≤ M := by exact_mod_cast hm
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 10
  rw [←Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at he
  linarith only [he,hh]

theorem mask_growth {a y : ℝ} (ha : 100 ≤ a) (hy : y ≤ Real.exp (a/4)) :
    1000*(a+y)+1 ≤ Real.exp (a/2) := by
  have hh : 10^5 ≤ Real.exp (a/4) := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 20
    rw [←Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at he
    exact (le_trans (by norm_num) he).trans (Real.exp_le_exp.mpr (by linarith))
  rw [show a/2 = a/4+a/4 by ring,Real.exp_add]
  linarith only [hy,hh,Real.add_one_le_exp (a/4),
    mul_le_mul_of_nonneg_right hh (Real.exp_pos (a/4)).le]

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.early_zero {p : MarkIndex} {P : ℝ[X]}
    (ha : p ∈ sampledSites L n (Finset.Ico (firstLayer k) (groupCutoff L n)) z)
    (hd : filterPoly (groupDrops m L M n i z) (sitePosition (m i)) ∣ P)
    (he : earlyMask m M i p) : P.eval (sitePosition (m i) p) = 0 := by
  obtain ⟨hl,hj,hf⟩ := sampled_mem.mp ha
  have hx : Real.log ((p.2:ℝ)+1) < Real.log (m p.1) := by
    have hv := he.1
    unfold leadDistance at hv
    linarith only [hv,pad_min h.size.size]
  have hb := splice_available (n:=n) h.par h.scale.large (zero_lt_one.trans_le h.scale.hh) z
    (p:=p) (Or.inr hx)
  have ht : p ∈ groupDrops m L M n i z := by
    classical
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2,Finset.mem_range.mpr
        (Nat.lt_succ_of_le hj)⟩,he,?_⟩
    unfold flagAt
    rw [←hb]
    exact hf
  apply eval_eq_zero_of_dvd_of_eval_eq_zero hd
  rw [eval_filterPoly]
  exact Finset.prod_eq_zero ht (by simp [lossFactor])

theorem ErrorSetup.lead {p : MarkIndex} {a : ℝ}
    (hx : sitePosition (m i) p + 1/m i ≤ Real.exp a) :
    Real.log (m p.1)-Real.log (m i)-a ≤ leadDistance m p.1 p.2 := by
  have hw := h.positive i
  rw [sitePosition,←add_div,←Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_div (by positivity) hw.ne',Real.log_exp] at hx
  unfold leadDistance
  linarith only [hx]

theorem ErrorSetup.after_mask {p : MarkIndex} {y : ℝ}
    (hl : i ≤ p.1) (hg : 100 ≤ layerGap m i p.1)
    (hm : Real.log M ≤ layerGap m i p.1/4) (hy : y ≤ Real.exp (layerGap m i p.1/4))
    (hx : sitePosition (m i) p ≤ 1000*(layerGap m i p.1+y)) : earlyMask m M i p := by
  have hs : 1/m i ≤ 1 := div_le_one_of_le₀ (by linarith [h.scales i]) (h.positive i).le
  have he := h.lead (p:=p) ((add_le_add hx hs).trans (mask_growth hg hy))
  rw [←h.gap_after hl] at he
  exact ⟨by linarith only [hm,he,hg],by linarith only [he,h.gap_le p.1]⟩

end KacChapterSeven
