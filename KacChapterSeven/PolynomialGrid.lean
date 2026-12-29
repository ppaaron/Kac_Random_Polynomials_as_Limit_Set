import KacFiniteMomentLimitSet.SeparatedLagrangeBound
import KacChapterSeven.PolynomialSlope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacFiniteMomentLimitSet

theorem polynomial_grid_bound {r : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ r)
    {L x B : ℝ} (hL : 0 < L) (hx : (r:ℝ) ≤ L*x) (hb : 0 ≤ B)
    (hv : ∀ t ∈ Icc (0:ℝ) (r/L), |P.eval t| ≤ B) :
    |P.eval x| ≤ B * ((2*L*x)^r / r.factorial) := by
  let z : Fin (r+1) → ℝ := fun j => j.val / L - x
  have hm (j : Fin (r+1)) : (j.val:ℝ) / L ∈ Icc (0:ℝ) (r/L) :=
    ⟨by positivity, div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by have := j.isLt; omega)) hL.le⟩
  have hs (i j : Fin (r+1)) : L⁻¹ * |(i.val:ℝ)-j.val| ≤ |z i-z j| := by
    dsimp only [z]
    rw [sub_sub_sub_cancel_right,←sub_div,abs_div,abs_of_pos hL,div_eq_inv_mul]
  have hz (j) : |z j| ≤ x := by
    unfold z
    rw [abs_of_nonpos (sub_nonpos.mpr ((hm j).2.trans
      ((div_le_iff₀ hL).mpr (by linarith))))]
    linarith [(hm j).1]
  let F := P.comp (X+C x)
  have hf : F.degree < ((r+1:ℕ):WithBot ℕ) := by
    have hq : F.natDegree ≤ r := by simpa [F,natDegree_comp] using hp
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq)
  have he (j) : |F.eval (z j)| ≤ B := by
    simpa only [F,eval_comp,eval_add,eval_X,eval_C,z,sub_add_cancel] using hv _ (hm j)
  have h := abs_coeff_le_of_separated_samples z (inv_pos.mpr hL) hs hz hb hf he (l:=0) (by omega)
  simp only [coeff_zero_eq_eval_zero,F,eval_comp,eval_add,eval_X,eval_C,zero_add,
    Nat.add_sub_cancel,Nat.choose_zero_right,Nat.cast_one,mul_one,tsub_zero] at h
  refine h.trans_eq ?_
  rw [inv_pow,mul_pow,mul_pow]
  field_simp

end KacChapterSeven
