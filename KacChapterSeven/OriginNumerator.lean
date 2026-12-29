import KacChapterSeven.OriginRatio

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def originWidth (U : ℝ) := 1/(16*U)

theorem origin_width_bounds {U : ℝ} (hu : 1 ≤ U) :
    0 < originWidth U ∧ originWidth U ≤ 1 ∧
    -Real.log (originWidth U) ≤ 16*U ∧
    -Real.log (1-Real.exp (-originWidth U)) ≤ 17*U := by
  let c := originWidth U
  have hc : 0 < c := by unfold c originWidth; positivity
  have he : c⁻¹ = 16*U := by simp [c,originWidth]
  refine ⟨hc, (div_le_iff₀ (by positivity : 0 < 16*U)).mpr (by linarith),?_,?_⟩
  · rw [← Real.log_inv,he]
    exact Real.log_le_self (by positivity)
  rw [←Real.log_inv]
  have h : 0 < 1-Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (Real.log_le_self (inv_pos.mpr h).le).trans
  apply le_trans _ (show 1+c⁻¹ ≤ 17*U by rw [he]; linarith)
  rw [inv_le_iff_one_le_mul₀ h, Real.exp_neg]
  field_simp
  linarith only [Real.add_one_le_exp c]

theorem origin_numerator {s M U : ℝ} {k a ℓ : ℕ}
    (hu : 1 ≤ U) (hs : s ≤ M) (ha : (a:ℝ)+1 ≤ M) (hl : (ℓ:ℝ)+1 ≤ M)
    (hk : (k:ℝ) ≤ M) (hk' : 0 < k) (hu' : Real.log M ≤ U) :
    Real.log ((Real.exp s / (1/originBand s a))*((a:ℝ)+1)^2) +
      Real.log (k.factorial : ℝ) - (k:ℝ)*Real.log (originWidth U) + originWidth U +
      ((ℓ:ℝ)+1)*(-Real.log (1 - Real.exp (-originWidth U))) ≤ 41*M*U := by
  have hm : 1 ≤ M := by linarith only [ha,Nat.cast_nonneg (α:=ℝ) a]
  have ht := le_mul_of_one_le_right (show 0 ≤ M by linarith) hu
  obtain ⟨_,hc,hc',he⟩ := origin_width_bounds hu
  have hA : Real.log ((Real.exp s / (1/originBand s a))*((a:ℝ)+1)^2) ≤ 6*M := by
    unfold originBand
    rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
      one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast
    linarith only [Real.log_le_self (show 0 ≤ (a:ℝ)+1 by positivity),ha,hs]
  have hB : Real.log (k.factorial:ℝ) ≤ M*U := by
    have ht' : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    apply (Real.log_le_log (by positivity) ht').trans
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) hk).trans hu')
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have hC := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α:=ℝ) k)
  have hD := mul_le_mul_of_nonneg_left he (show 0 ≤ (ℓ:ℝ)+1 by positivity)
  linarith only [ht,hA,hB,hC,hD,hc,hm,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ U),
    mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ U)]

end KacChapterSeven
