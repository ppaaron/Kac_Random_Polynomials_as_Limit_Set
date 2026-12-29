import KacChapterSeven.PolynomialVariation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611 KacFiniteMomentLimitSet

theorem damped_abel {P : ℝ[X]} {x M B : ℝ} {a b : ℕ} {g : Path}
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hf : ∀ i ∈ Finset.Ico a b, |dampedPolynomial P x i| ≤ M)
    (hg : ∀ k, a < k → k ≤ b → |∑ i ∈ Finset.Ico a k, g i| ≤ B) :
    |∑ i ∈ Finset.Ico a b, dampedPolynomial P x i*g i| ≤ (3+4*P.natDegree)*M*B := by
  by_cases hab : a < b
  · rw [abel_local _ _ hab]
    have hv := damped_variation hm (by omega : a ≤ b-1) (P:=P) (x:=x) (fun i hi => hf i (by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Ico.mpr ⟨h₁,by omega⟩))
    have hl := hf (b-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    have hsum : (∑ i ∈ Finset.Ico a (b-1),
        |(dampedPolynomial P x (i+1)-dampedPolynomial P x i) *
        ∑ j ∈ Finset.Ico a (i+1), g j|) ≤ (2+4*P.natDegree)*M*B := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hv hb)
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg _ (by omega) (by omega)) (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply (add_le_add (mul_le_mul hl (hg b hab le_rfl) (abs_nonneg _) hm)
      ((Finset.abs_sum_le_sum_abs _ _).trans hsum)).trans
    exact le_of_eq (by ring)
  rw [Finset.Ico_eq_empty_of_le (not_lt.mp hab),Finset.sum_empty,abs_zero]
  positivity

def filteredPower (E : Finset ℕ) (d : ℕ) (A : ℝ) :=
  finiteExponentFilter E * X^d * C A

theorem filteredPower_degree (E : Finset ℕ) (d : ℕ) (A : ℝ) :
    (filteredPower E d A).natDegree ≤ E.card+d := by
  rw [filteredPower]
  apply (natDegree_mul_le).trans
  rw [natDegree_C,add_zero]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow,finiteExponentFilter]
  apply Nat.add_le_add_right
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,le_refl]

theorem filteredPower_eval (E : Finset ℕ) (d i : ℕ) (A x : ℝ) :
    dampedPolynomial (filteredPower E d A) x i =
      (finiteExponentFilter E).eval (i:ℝ) * kacLogDerivativeWeight x d i * A := by
  rw [dampedPolynomial,filteredPower,eval_mul,eval_mul,eval_pow,eval_X,eval_C,
    kacLogDerivativeWeight]
  ring

end KacChapterSeven
