import KacLimitSet2611.RootCounts
import KacLimitSet2611.ReciprocalPolynomial

/-! The reciprocal map embeds the nonzero roots of a truncated unit
interval into the exterior roots of the original polynomial. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem kacEval_zero (ξ : ℕ → ℝ) (n : ℕ) : kacEval ξ n 0=ξ 0 := by
  unfold kacEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

theorem kacPolynomial_ne_zero_of_constant {ξ : ℕ → ℝ} (hξ : ξ 0≠0) (n : ℕ) :
    kacPolynomial ξ n≠0 := by
  intro h
  apply hξ
  rw [←kacEval_zero ξ n,←kacPolynomial_eval,h,Polynomial.eval_zero]

theorem realRootCount_eq_ncard_isRoot {P : Polynomial ℝ} (hP : P≠0) (A : Set ℝ) :
    realRootCount P A={x | x∈A ∧ P.IsRoot x}.ncard := by
  classical
  unfold realRootCount
  have he : ((P.roots.toFinset.filter (fun x => x∈A) : Finset ℝ):Set ℝ) =
      {x | x∈A ∧ P.IsRoot x} := by
    ext x
    simp [Polynomial.mem_roots hP,and_comm]
  rw [←he,Set.ncard_coe_finset]

theorem reciprocal_ncard_eq_rootCount (ξ : ℕ → ℝ) (n : ℕ) (S : Set ℝ)
    (hc : ξ 0≠0) (hn : ξ n≠0) :
    {y | y∈S ∧ kacEval (fun j => ξ (n-j)) n y=0}.ncard =
      realRootCount (kacPolynomial ξ n) {x | x≠0 ∧ x⁻¹∈S} := by
  let A := {y | y∈S ∧ kacEval (fun j => ξ (n-j)) n y=0}
  let B := {x | x∈{x : ℝ | x≠0 ∧ x⁻¹∈S} ∧ (kacPolynomial ξ n).IsRoot x}
  have hP := kacPolynomial_ne_zero_of_constant hc n
  have hB : (fun x : ℝ => x⁻¹) '' A = B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy₀ : y≠0 := by
        intro h
        have hh := hy.2
        rw [h,kacEval_zero,Nat.sub_zero] at hh
        exact hn hh
      refine ⟨⟨inv_ne_zero hy₀,by rw [inv_inv]; exact hy.1⟩,?_⟩
      change (kacPolynomial ξ n).eval y⁻¹=0
      rw [kacPolynomial_eval]
      have hh : reciprocalEval ξ n y=0 := hy.2
      rw [reciprocalEval_eq ξ n hy₀] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hy₀)
    · intro hx
      refine ⟨x⁻¹,⟨hx.1.2,?_⟩,inv_inv _⟩
      change reciprocalEval ξ n x⁻¹=0
      rw [reciprocalEval_eq ξ n (inv_ne_zero hx.1.1),inv_inv,←kacPolynomial_eval]
      exact mul_eq_zero.mpr (Or.inr hx.2)
  rw [realRootCount_eq_ncard_isRoot hP]
  change A.ncard=B.ncard
  rw [←hB,ncard_image_of_injective _ inv_injective]

theorem reciprocalCore_ncard_eq_rootCount (ξ : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (hc : ξ 0≠0) (hn : ξ n≠0) :
    {y | y∈Icc (-r) r ∧ kacEval (fun j => ξ (n-j)) n y=0}.ncard =
      realRootCount (kacPolynomial ξ n) {x | x≠0 ∧ |x⁻¹|≤r} := by
  simpa only [Set.mem_Icc,←abs_le] using reciprocal_ncard_eq_rootCount ξ n (Icc (-r) r) hc hn

theorem reciprocalUnit_ncard_eq_exterior (ξ : ℕ → ℝ) (n : ℕ)
    (hc : ξ 0≠0) (hn : ξ n≠0) :
    {y | y∈Ioo (-1:ℝ) 1 ∧ kacEval (fun j => ξ (n-j)) n y=0}.ncard =
      realRootCount (kacPolynomial ξ n) {x | 1 < |x|} := by
  have h : {x : ℝ | x≠0 ∧ x⁻¹ ∈ Ioo (-1:ℝ) 1}={x | 1 < |x|} := by
    ext x
    change x≠0 ∧ (-1 < x⁻¹ ∧ x⁻¹ < 1) ↔ 1 < |x|
    rw [←abs_lt]
    by_cases hx : x=0
    · simp [hx]
    · rw [abs_inv,inv_lt_one₀ (abs_pos.mpr hx)]
      exact ⟨And.right,fun hq => ⟨hx,hq⟩⟩
  rw [←h]
  exact reciprocal_ncard_eq_rootCount ξ n (Ioo (-1:ℝ) 1) hc hn

theorem reciprocalCore_ncard_le_exterior (ξ : ℕ → ℝ) (n : ℕ) {r : ℝ}
    (hr : r < 1) (hc : ξ 0≠0) (hn : ξ n≠0) :
    {y | y∈Icc (-r) r ∧ kacEval (fun j => ξ (n-j)) n y=0}.ncard ≤
      realRootCount (kacPolynomial ξ n) {x | 1 < |x|} := by
  rw [reciprocalCore_ncard_eq_rootCount ξ n r hc hn]
  apply realRootCount_mono
  intro x hx
  have h : |x⁻¹| < 1 := hx.2.trans_lt hr
  rw [abs_inv,inv_lt_one₀ (abs_pos.mpr hx.1)] at h
  exact h

end KacLimitSet2611
