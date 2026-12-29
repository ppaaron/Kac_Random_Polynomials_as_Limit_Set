import KacChapterSeven.PrefixTrials

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem lead_exclusive {t : ℝ} (ht : 0 < t) {m n : ℕ} (hmn : m < n) :
    Disjoint (lead t m) (lead t n) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h₁ := hy.1 1 (by norm_num) m hmn.le
  have h₂ := hy.1 1 (by norm_num) (m+1) hmn
  simp only [one_pow,one_mul,Finset.sum_range_succ] at h₁ h₂
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,show 16*t < x m from hx.2,ht]

def trialSet (k : ℕ) := ⋃ j : Fin (trials k), lead (markSize k) j.val

theorem trial_meas (k : ℕ) : MeasurableSet (trialSet k) :=
  MeasurableSet.iUnion fun _ => lead_meas _ _

def success : ℝ := normalizer / (8192 * errorConstant)

theorem success_positive : 0 < success :=
  div_pos normalizer_pos (mul_pos (by norm_num) errorConstant_pos)

/-- A fixed positive lower bound for the probability of finding a leading
coefficient that dominates both signed partial sums, at arbitrarily large scales. -/
theorem trial_probability :
    ∀ᶠ k in atTop, success ≤ outP.real (trialSet k) := by
  letI := outP_probability
  filter_upwards [trials_bounds,quiet_probability,
    height_tendsto.eventually (eventually_ge_atTop (4*shift))] with k hk hq hbig
  have hh := height_pos k
  have hp := zero_lt_one.trans_le (scale_one_le k)
  have hc := errorConstant_pos
  have hn := normalizer_pos
  have ht : 0 < markSize k := div_pos hh (by norm_num)
  have hd : Pairwise (fun i j : Fin (trials k) =>
      Disjoint (lead (markSize k) i.val) (lead (markSize k) j.val)) := by
    intro i j hij
    rcases lt_or_gt_of_ne (mt Fin.ext hij) with h|h
    · exact lead_exclusive ht h
    · exact (lead_exclusive ht h).symm
  rw [trialSet,measureReal_iUnion_fintype hd (fun i => lead_meas _ _)]
  let p := normalizer / (2 * scale k * height k)
  have h (j : Fin (trials k)) : 1/2*p ≤ outP.real (lead (markSize k) j.val) := by
    have h₁ := hq j.val j.isLt.le
    rw [measureReal_compl (quiet_meas _ _),probReal_univ] at h₁
    rw [lead_probability,show 16 * markSize k = height k/4 by unfold markSize; ring]
    exact mul_le_mul (by linarith only [h₁]) (outward_spike k hbig)
      (by unfold p; positivity) measureReal_nonneg
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hk.1 (by unfold p; positivity : 0 ≤ 1/2*p))
  unfold success p
  exact le_of_eq (by field_simp; ring)

end KacChapterSeven
