import KacChapterSeven.SquareNodeProducts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial
open Finset

def squareSite {d : ℕ} (j : Fin d) := ((j.val:ℝ)+1)^2

theorem squareSite_bounds {d : ℕ} (j : Fin d) : 1 ≤ squareSite j ∧ squareSite j ≤ (d:ℝ)^2 := by
  have h : (j.val:ℝ)+1 ≤ d := by exact_mod_cast j.isLt
  exact ⟨one_le_pow₀ (le_add_of_nonneg_left (by positivity)),pow_le_pow_left₀ (by positivity) h _⟩

theorem squareSite_injective (d : ℕ) : Function.Injective (@squareSite d) := by
  intro i j h
  have hs : (i.val:ℝ)+1 = j.val+1 := by
    unfold squareSite at h
    nlinarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  exact Fin.ext (Nat.cast_injective (R:=ℝ) (add_right_cancel hs))

theorem square_basis {d : ℕ} (i : Fin d) :
    |(Lagrange.basis univ squareSite i).eval 0| ≤ 2 := by
  let S := univ.erase i
  have hp : 0 < ∏ j ∈ S, |squareSite i - squareSite j| :=
    prod_pos (fun j hj => abs_pos.mpr (sub_ne_zero.mpr
      (fun h => (Finset.mem_erase.mp hj).1 ((squareSite_injective d h).symm))))
  have hv (j : Fin d) : |squareSite j| = squareSite j :=
    abs_of_nonneg (zero_le_one.trans (squareSite_bounds j).1)
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [eval_prod,Finset.abs_prod]
  simp only [eval_mul,eval_C,eval_sub,eval_X,zero_sub,abs_mul,abs_inv,abs_neg,hv,
    prod_mul_distrib,prod_inv_distrib]
  rw [inv_mul_eq_div,div_le_iff₀ hp]
  exact squareProduct d i

theorem square_interpolation {d : ℕ} {P : ℝ[X]} {B : ℝ} (hp : P.degree < d)
    (hv : ∀ j : Fin d, |P.eval (squareSite j)| ≤ B) : |P.eval 0| ≤ d*(B*2) := by
  have h := Lagrange.eq_interpolate (s:=univ) (squareSite_injective d).injOn
    (f:=P) (by simpa only [card_univ,Fintype.card_fin] using hp)
  rw [h,Lagrange.interpolate_apply,eval_finset_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (B*2) ?_).trans_eq (by
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul])
  intro i _
  rw [eval_mul,eval_C,abs_mul]
  exact mul_le_mul (hv _) (square_basis _) (abs_nonneg _) ((abs_nonneg _).trans (hv i))

theorem square_derivative {d : ℕ} {P : ℝ[X]} {B : ℝ} (hp : P.natDegree ≤ d)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) ((d:ℝ)^2), |P.eval t| ≤ B) :
    |(derivative P).eval 0| ≤ 4*d*B := by
  have hd : P.divX.degree < d := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hb := hv 0 ⟨le_rfl,sq_nonneg _⟩
  have hh (j : Fin d) : |P.divX.eval (squareSite j)| ≤ 2*B := by
    obtain ⟨h1,h2⟩ := squareSite_bounds j
    have he := congrArg (eval (squareSite j)) (divX_mul_X_add P)
    rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at he
    have ha := hv (squareSite j) ⟨zero_le_one.trans h1,h2⟩
    have hu := mul_le_mul_of_nonneg_left h1 (abs_nonneg (P.divX.eval (squareSite j)))
    have hh' := congrArg abs (eq_sub_of_add_eq he)
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans h1)] at hh'
    rw [mul_one,hh'] at hu
    exact hu.trans ((abs_sub _ _).trans (by linarith))
  have hh' := square_interpolation hd hh
  rw [←coeff_zero_eq_eval_zero,coeff_divX] at hh'
  simp only [←coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_zero,zero_add,mul_one] at hh' ⊢
  linarith only [hh']

end KacChapterSeven
