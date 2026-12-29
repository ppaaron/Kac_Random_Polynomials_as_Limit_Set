import KacChapterSeven.DiscreteVariation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def dampedPolynomial (P : ℝ[X]) (x : ℝ) (i : ℕ) :=
  P.eval (i:ℝ) * Real.exp (-x*i)

theorem damped_difference (P : ℝ[X]) (x : ℝ) (i : ℕ) :
    dampedPolynomial P x (i+1) - dampedPolynomial P x i =
      (discreteDifference P x).eval (i:ℝ) * Real.exp (-x*i) := by
  rw [dampedPolynomial,dampedPolynomial,discreteDifference,eval_sub,eval_mul,eval_comp,
    eval_add,eval_X,eval_one,eval_C,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
  ring

theorem damped_variation {P : ℝ[X]} {x M : ℝ} {a b : ℕ}
    (hm : 0 ≤ M) (hab : a ≤ b) (hf : ∀ i ∈ Finset.Icc a b, |dampedPolynomial P x i| ≤ M) :
    ∑ i ∈ Finset.Ico a b, |dampedPolynomial P x (i+1)-dampedPolynomial P x i| ≤
      (2+4*P.natDegree)*M := by
  apply (bounded_variation_of_polarity (P:=discreteDifference P x) hm hab hf ?_).trans
  · have := discreteDifference_degree P x
    gcongr
  · intro i
    rw [damped_difference,abs_mul,polarity_action,abs_of_pos (Real.exp_pos _),mul_assoc]

theorem abel_local (f g : Path) {a b : ℕ} (hab : a < b) :
    ∑ i ∈ Finset.Ico a b, f i*g i =
      f (b-1) * (∑ i ∈ Finset.Ico a b, g i) -
        ∑ i ∈ Finset.Ico a (b-1), (f (i+1)-f i) * ∑ j ∈ Finset.Ico a (i+1), g j := by
  have h := Finset.sum_Ico_by_parts f g hab
  simp only [smul_eq_mul] at h
  rw [h,Finset.sum_Ico_eq_sub g hab.le]
  have he : (∑ i ∈ Finset.Ico a (b-1), (f (i+1)-f i) * ∑ j ∈ Finset.Ico a (i+1), g j) =
      ∑ i ∈ Finset.Ico a (b-1), (f (i+1)-f i) * ((∑ j ∈ Finset.range (i+1), g j) -
        ∑ j ∈ Finset.range a, g j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_Ico_eq_sub g ((Finset.mem_Ico.mp hi).1.trans (Nat.le_succ _))]
  rw [he]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_Ico_sub f (by omega : a ≤ b-1)]
  ring

end KacChapterSeven
