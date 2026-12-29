import KacChapterSeven.CorePrefix
import KacLimitSet2611.KacAffineSqrtPrefixC1

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem early_decay {n : ℕ} {t : ℝ} (B : ℕ) (ht : 1 ≤ logHorizon n)
    (ha : startSite (B+11) n ≤ t) :
    14*(3*(2*logHorizon n^B+1))*Real.exp (-t) ≤ 126*(logHorizon n^11)⁻¹ := by
  let T := logHorizon n
  have hp : 0 < T := horizon_pos n
  have he : Real.exp (-t) ≤ (T^(B+11))⁻¹ := by
    apply (Real.exp_le_exp.mpr (neg_le_neg ha)).trans_eq
    unfold startSite
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  change 14*(3*(2*T^B+1))*(T^(B+11))⁻¹ ≤ 126*(T^11)⁻¹
  rw [pow_add]
  field_simp
  linarith only [one_le_pow₀ ht (n:=B)]

theorem core_tolerance {m n : ℕ} {t : ℝ} (B : ℕ) (ht : 100 ≤ logHorizon n)
    (hm : logHorizon n ^ 11 ≤ (m:ℝ)+1) (ha : startSite (B+11) n ≤ t) :
    ((m:ℝ)+1)⁻¹ + (14*(3*(2*logHorizon n^B+1))*Real.exp (-t) +
      280*(30*(logHorizon n^11)⁻¹)) + ((m:ℝ)+1)⁻¹ ≤ jetScale (logHorizon n)/2 := by
  let T := logHorizon n
  have hp : 0 < T := horizon_pos n
  have hi := inv_anti₀ (pow_pos hp 11) hm
  apply le_trans _ (show 8528*(T^11)⁻¹ ≤ jetScale T/2 from ?_)
  · linarith only [hi,early_decay B (show 1 ≤ logHorizon n by linarith only [ht]) ha]
  · unfold jetScale
    have hh : 17056 ≤ T^6 := by
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) (show 100 ≤ T from ht) 6)
      norm_num
    rw [show (11:ℕ) = 5+6 by decide,pow_add]
    field_simp
    linarith only [hh]

end KacChapterSeven
