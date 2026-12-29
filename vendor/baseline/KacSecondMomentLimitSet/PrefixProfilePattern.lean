import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

def prefixProfilePattern (B m : ℕ) (i : Fin B) : Bool := decide (i.val < m)

theorem prefix_profile_pattern_sum (B m : ℕ) (hm : m ≤ B) (c : ℝ) :
    (∑ i : Fin B, if prefixProfilePattern B m i then c else 0) = c*(m : ℝ) := by
  simp only [prefixProfilePattern,decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then c else 0) B,←sum_filter]
  have hFilter : (range B).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hFilter]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem prefix_profile_pattern_bounds (B m : ℕ) (hm : m ≤ B) (c τ L : ℝ)
    (x : Fin B → ℝ)
    (h : ∀ i, ((if prefixProfilePattern B m i then c else 0)-τ)*L ≤ x i ∧
      x i ≤ ((if prefixProfilePattern B m i then c else 0)+τ)*L) :
    c*L*(m : ℝ)-τ*L*(B : ℝ) ≤ ∑ i, x i ∧
      (∑ i, x i) ≤ c*L*(m : ℝ)+τ*L*(B : ℝ) := by
  have hLo := sum_le_sum (s := (univ : Finset (Fin B))) (fun i _ => (h i).1)
  have hHi := sum_le_sum (s := (univ : Finset (Fin B))) (fun i _ => (h i).2)
  have hMain := prefix_profile_pattern_sum B m hm c
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,←sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hMain] at hLo hHi
  constructor <;> nlinarith only [hLo,hHi]

end KacSecondMomentLimitSet
