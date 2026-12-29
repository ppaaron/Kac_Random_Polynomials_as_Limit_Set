import KacLimitSet2611.ReciprocalCoreRootCounts

/-! Reciprocity at the nominal degree, including when the leading
coefficient vanishes. The reciprocal variable is restricted away from zero. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

theorem kacPolynomial_eq_zero_iff (ξ : ℕ → ℝ) (n : ℕ) :
    kacPolynomial ξ n = 0 ↔ ∀ j ≤ n, ξ j = 0 := by
  constructor
  · intro h j hj
    have he := kacPolynomial_coeff ξ hj
    rw [h,Polynomial.coeff_zero] at he
    exact he.symm
  · intro h
    unfold kacPolynomial
    apply Finset.sum_eq_zero
    intro j hj
    rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),Polynomial.C_0,zero_mul]

def reverseKacCoefficients (n : ℕ) (ξ : ℕ → ℝ) (j : ℕ) : ℝ := ξ (n-j)

theorem kacPolynomial_reverse_eq_zero_iff (ξ : ℕ → ℝ) (n : ℕ) :
    kacPolynomial (reverseKacCoefficients n ξ) n=0 ↔ kacPolynomial ξ n=0 := by
  rw [kacPolynomial_eq_zero_iff,kacPolynomial_eq_zero_iff]
  constructor
  · intro h j hj
    have h' := h (n-j) (Nat.sub_le n j)
    unfold reverseKacCoefficients at h'
    rwa [Nat.sub_sub_self hj] at h'
  · exact fun h j _ => h (n-j) (Nat.sub_le n j)

theorem realRootCount_reverse_punctured (ξ : ℕ → ℝ) (n : ℕ) (S : Set ℝ) :
    realRootCount (kacPolynomial (reverseKacCoefficients n ξ) n) (S \ {0}) =
      realRootCount (kacPolynomial ξ n) {x | x≠0 ∧ x⁻¹∈S} := by
  let P := kacPolynomial ξ n
  let Q := kacPolynomial (reverseKacCoefficients n ξ) n
  by_cases hP : P=0
  · have hQ : Q=0 := (kacPolynomial_reverse_eq_zero_iff ξ n).mpr hP
    change realRootCount Q _ = realRootCount P _
    rw [hQ,hP,realRootCount_zero,realRootCount_zero]
  have hQ : Q≠0 := fun h => hP ((kacPolynomial_reverse_eq_zero_iff ξ n).mp h)
  change realRootCount Q _ = realRootCount P _
  rw [realRootCount_eq_ncard_isRoot hQ,realRootCount_eq_ncard_isRoot hP]
  let A := {y | y∈S \ {0} ∧ Q.IsRoot y}
  let B := {x | x∈{x : ℝ | x≠0 ∧ x⁻¹∈S} ∧ P.IsRoot x}
  have h : (fun x : ℝ => x⁻¹) '' A=B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy₀ : y≠0 := hy.1.2
      refine ⟨⟨inv_ne_zero hy₀,?_⟩,?_⟩
      · simpa only [inv_inv] using hy.1.1
      · have hz : Q.eval y=0 := hy.2
        change (kacPolynomial (reverseKacCoefficients n ξ) n).eval y=0 at hz
        rw [kacPolynomial_eval] at hz
        change reciprocalEval ξ n y=0 at hz
        rw [reciprocalEval_eq ξ n hy₀] at hz
        change (kacPolynomial ξ n).eval y⁻¹ = 0
        rw [kacPolynomial_eval]
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hy₀)
    · intro hx
      refine ⟨x⁻¹,⟨⟨hx.1.2,inv_ne_zero hx.1.1⟩,?_⟩,inv_inv _⟩
      change (kacPolynomial (reverseKacCoefficients n ξ) n).eval x⁻¹=0
      rw [kacPolynomial_eval]
      change reciprocalEval ξ n x⁻¹=0
      rw [reciprocalEval_eq ξ n (inv_ne_zero hx.1.1),inv_inv,←kacPolynomial_eval]
      exact mul_eq_zero.mpr (Or.inr hx.2)
  change A.ncard=B.ncard
  rw [←h,ncard_image_of_injective _ inv_injective]

theorem realRootCount_reverse_unit_eq_exterior (ξ : ℕ → ℝ) (n : ℕ) :
    realRootCount (kacPolynomial (reverseKacCoefficients n ξ) n) (Ioo (-1:ℝ) 1 \ {0}) =
      realRootCount (kacPolynomial ξ n) {x | 1 < |x|} := by
  rw [realRootCount_reverse_punctured]
  congr 1
  ext x
  change x≠0 ∧ (-1 < x⁻¹ ∧ x⁻¹ < 1) ↔ 1 < |x|
  rw [←abs_lt]
  by_cases hx : x=0
  · simp [hx]
  · rw [abs_inv,inv_lt_one₀ (abs_pos.mpr hx)]
    exact ⟨And.right,fun hq => ⟨hx,hq⟩⟩

theorem realRootCount_union_le (P : Polynomial ℝ) (A B : Set ℝ) :
    realRootCount P (A ∪ B) ≤ realRootCount P A + realRootCount P B := by
  classical
  by_cases hP : P=0
  · simp [hP,realRootCount_zero]
  simp only [realRootCount_eq_ncard_isRoot hP]
  have he : {x | x ∈ A ∪ B ∧ P.IsRoot x} =
      {x | x∈A ∧ P.IsRoot x} ∪ {x | x∈B ∧ P.IsRoot x} := by
    ext x
    simp only [mem_setOf_eq,mem_union]
    tauto
  rw [he]
  exact ncard_union_le _ _

theorem realRootCount_eq_ncard_kacEval_of_ne_zero {ξ : ℕ → ℝ} {n : ℕ} (hP : kacPolynomial ξ n≠0)
    (S : Set ℝ) :
    realRootCount (kacPolynomial ξ n) S={x | x∈S ∧ kacEval ξ n x=0}.ncard := by
  rw [realRootCount_eq_ncard_isRoot hP]
  unfold Polynomial.IsRoot
  simp only [kacPolynomial_eval]

end KacLimitSet2611
