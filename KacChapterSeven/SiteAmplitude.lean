import KacChapterSeven.SiteGroups

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {w x σ L : ℝ} {V : Finset MarkIndex} {f : ℝ → MarkIndex} {z : MarkTable}
  {m b : Path} {k : ℕ}

theorem exp_small_product (hL : 30 ≤ L) : L*(2*Real.exp (-L)) ≤ 1/2 := by
  have hh := Real.add_one_le_exp (L/2)
  have ht := pow_le_pow_left₀ (by linarith : 0 ≤ L/2+1) hh 2
  rw [sq (Real.exp _),←Real.exp_add,add_halves] at ht
  rw [Real.exp_neg,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  nlinarith

theorem TopSite.amplitude (h : TopSite w V f) (hw : 0 < w)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hz : validMarks (byLayer z))
    (hs : |σ| = 1) (hv : ∀ p ∈ V, ordinaryIndex k p.1)
    (hx : x ∈ V.image (sitePosition w)) (hc : ((positionGroup w V x).card:ℝ) ≤ L) :
    1/2 ≤ |siteAmp w V f b σ z x| ∧ |siteAmp w V f b σ z x| ≤ 3 := by
  let A := |b (f x).1|
  let U := (positionGroup w V x).erase (f x)
  have ht := hv _ (h.mem _ hx)
  have ha : 0 < A := ht.nonzero hp hL
  have hf (p) (hh : p ∈ U) : |signedTerm b σ z p| ≤ A*(2*Real.exp (-L)) := by
    have hj := hv p (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).1
    have hb := Nat.cast_le (α:=ℝ) |>.mpr (h.lower hw hx hh)
    rw [Nat.cast_succ] at hb
    refine (site_term b hz hs p).2.trans ?_
    rw [ht.amp_ratio hj hp hL,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith : L*((p.1:ℝ)-(f x).1) ≤ -L)) (by norm_num)) ha.le
  have hb : |∑ p ∈ U, signedTerm b σ z p| ≤ A/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
    have hu := (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card
      (Finset.erase_subset (f x) (positionGroup w V x)))).trans hc
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ 2*Real.exp (-L))).trans (exp_small_product hL)) ha.le
  rw [siteAmp,abs_div,abs_abs,le_div_iff₀ ha,div_le_iff₀ ha,
    ←Finset.add_sum_erase _ _ (h.fiber hx)]
  obtain ⟨hl,hr⟩ := site_term b hz hs (f x)
  unfold A U at *
  constructor
  · linarith only [hl,hb,abs_sub_abs_le_abs_add (signedTerm b σ z (f x))
      (∑ p ∈ (positionGroup w V x).erase (f x), signedTerm b σ z p)]
  apply (abs_add_le _ _).trans
  linarith only [hr,hb,ha]

end KacChapterSeven
