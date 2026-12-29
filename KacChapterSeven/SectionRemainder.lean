import KacChapterSeven.ClusterMaximal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem section_remainder {ξ : Path} {H y : ℝ} {K n : ℕ}
    (hn : K ≤ n) (hy : y ∈ Icc (0:ℝ) 1)
    (h : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ H) :
    |kacEval ξ n y - kacEval ξ K y| ≤ y^K*(2*H) := by
  have hH := (abs_nonneg _).trans (h 0 (by omega))
  rcases eq_or_lt_of_le hn with e|e
  · rw [e,sub_self,abs_zero]
    exact mul_nonneg (pow_nonneg hy.1 _) (by positivity)
  let r := n - (K+1)
  have he : n+1 = K+1+(r+1) := by unfold r; omega
  let u := fun j => ξ (K+1+j)
  have hsum (j : ℕ) (hj : j ≤ r+1) : |∑ i ∈ Finset.range j, u i| ≤ 2*H := by
    have ht := h (K+1+j) (by omega)
    rw [Finset.sum_range_add] at ht
    have hh := h (K+1) (by omega)
    unfold u
    rw [abs_le] at ht hh ⊢
    constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2]
  have hv := abs_kacEval_le_of_abs_prefix hy hsum
  have hid : kacEval ξ n y - kacEval ξ K y = y^(K+1) * kacEval u r y := by
    unfold kacEval
    rw [he,Finset.sum_range_add,add_sub_cancel_left,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold u
    rw [pow_add]
    ring
  rw [hid,abs_mul,abs_pow,abs_of_nonneg hy.1]
  exact mul_le_mul (pow_le_pow_of_le_one hy.1 hy.2 (Nat.le_succ K)) hv
    (abs_nonneg _) (pow_nonneg hy.1 _)

theorem strip_power_decay {K : ℕ} (hK : 0 < (K:ℝ)) (c : ℝ) (hs : stripWidth K c ≤ 1) :
    (1-stripWidth K c)^K ≤ Real.exp (-(c*logStep K)) := by
  have hh := Real.add_one_le_exp (-stripWidth K c)
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hs)
    (by linarith : 1-stripWidth K c ≤ Real.exp (-stripWidth K c)) K)
  rw [← Real.exp_nat_mul,mul_neg,stripWidth,mul_div_cancel₀ _ hK.ne']

theorem propagate_endpoint_value {K n : ℕ} (hK : 0 < (K:ℝ)) (hn : K ≤ n)
    {H c δ t : ℝ} (hH : 0 < H) (hc : 3*t ≤ c) (hd : 3*t ≤ δ)
    (ht : 12 ≤ Real.exp (t*logStep K)) (hs : stripWidth K c ∈ Icc (0:ℝ) 1)
    {ξ : Path} (hξ : ξ 0 ≠ 0) (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ H)
    (hval : H * Real.exp (-2*(t*logStep K)) / 4 <
      |kacEval ξ K (1-stripWidth K c)|) :
    EndpointValue ξ n (stripWidth K c) (δ*logStep K) := by
  refine ⟨hξ,H,hH,hpartial,?_⟩
  let T := logStep K
  have hT : 0 ≤ T := Real.log_nonneg (by simp)
  let y := 1-stripWidth K c
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hrest := (section_remainder hn hy hpartial).trans
    (mul_le_mul_of_nonneg_right (strip_power_decay hK c hs.2) (by positivity))
  have hsmall (a : ℝ) (ha : 3*t ≤ a) : Real.exp (-(a*T)) ≤ Real.exp (-3*(t*T)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ha hT])
  have he : 12 * Real.exp (-3*(t*T)) ≤ Real.exp (-2*(t*T)) := by
    have h := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-3*(t*T))).le
    rw [← Real.exp_add,show t*logStep K + -3*(t*T) = -2*(t*T) by unfold T; ring] at h
    exact h
  have hgoal : Real.exp (-(δ*T))*H ≤ |kacEval ξ n y| := by
    have e := abs_sub_abs_le_abs_sub (kacEval ξ K y) (kacEval ξ n y)
    rw [abs_sub_comm] at e
    change H*Real.exp (-2*(t*T))/4 < |kacEval ξ K y| at hval
    change _ ≤ Real.exp (-(c*T))*(2*H) at hrest
    linarith only [e,hrest,hval,mul_le_mul_of_nonneg_right he hH.le,
      mul_le_mul_of_nonneg_right (hsmall c hc) hH.le,
      mul_le_mul_of_nonneg_right (hsmall δ hd) hH.le]
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hgoal

end KacChapterSeven
