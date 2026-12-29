import KacChapterSeven.WeightedWindow
import KacChapterSeven.SharpGroup

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def filterPoly {ι : Type} (S : Finset ι) (p : ι → ℝ) : ℝ[X] :=
  ∏ i ∈ S, ((X-C (p i))*C (1+p i)⁻¹)

theorem eval_filterPoly {ι : Type} (S : Finset ι) (p : ι → ℝ) (x : ℝ) :
    (filterPoly S p).eval x = groupWeight S p x := by
  simp only [filterPoly,eval_prod,eval_mul,eval_sub,eval_X,eval_C,groupWeight,lossFactor,
    div_eq_mul_inv]

theorem filterPoly_degree {ι : Type} (S : Finset ι) (p : ι → ℝ) :
    (filterPoly S p).natDegree ≤ S.card := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => (1:ℕ)) ?_).trans_eq (by simp)
  intro i _
  exact natDegree_mul_le.trans (by simp)

theorem filterPoly_ne {ι : Type} {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) : filterPoly S p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i hi => mul_ne_zero (X_sub_C_ne_zero _)
    (C_ne_zero.mpr (inv_ne_zero (by linarith [hp i hi]))))

theorem filterPoly_union {ι : Type} [DecidableEq ι] {S U : Finset ι} (p : ι → ℝ)
    (hd : Disjoint S U) : filterPoly (S ∪ U) p = filterPoly S p * filterPoly U p :=
  Finset.prod_union hd

theorem filterPoly_zero {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    (filterPoly S id).eval x = 0 := by
  rw [eval_filterPoly, groupWeight]
  exact Finset.prod_eq_zero hx (by simp [lossFactor])

theorem filterPoly_bound {ι : Type} {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) {x : ℝ} (hx : 0 ≤ x) :
    |(filterPoly S p).eval x| ≤ (1+x)^S.card := by
  rw [eval_filterPoly,groupWeight,Finset.abs_prod]
  refine (Finset.prod_le_prod (g:=fun _ => 1+x) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
  intro i hi
  have h := hp i hi
  rw [lossFactor,abs_div,abs_of_pos (show 0 < 1+p i by linarith),div_le_iff₀ (by linarith)]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end KacChapterSeven
