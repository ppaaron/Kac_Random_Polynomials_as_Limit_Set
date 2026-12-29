import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The numerator of a Lagrange basis polynomial has the usual
binomial coefficient bound. -/
open Polynomial
open scoped BigOperators

namespace KacLimitSet2611

theorem abs_coeff_prod_X_sub_C_le {ι : Type*} (S : Finset ι) (z : ι → ℝ)
    {R : ℝ} (hz : ∀ i∈S, |z i| ≤ R) {l : ℕ} (hl : l≤S.card) :
    |(∏ i ∈ S, ((X:ℝ[X])-C (z i))).coeff l| ≤
      (S.card.choose l:ℝ)*R^(S.card-l) := by
  classical
  have he : (∏ i ∈ S, ((X:ℝ[X])-C (z i))).coeff l =
      ∑ T ∈ S.powersetCard (S.card-l), ∏ i ∈ T, -z i := by
    simpa only [Polynomial.C_neg,sub_eq_add_neg] using
      Finset.prod_X_add_C_coeff S (fun i => -z i) hl
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S.powersetCard (S.card-l), R^(S.card-l) := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hT
      rw [Finset.abs_prod,←hcard,←Finset.prod_const]
      simp only [abs_neg]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i hi => hz i (hsub hi))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Nat.choose_symm hl]

end KacLimitSet2611
