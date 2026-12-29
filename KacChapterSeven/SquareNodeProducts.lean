import KacChapterSeven.SharpGroup
import KacLimitSet2611.AffineGridLagrangeDenominator

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Finset

theorem rising_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.ascFactorial k ≤ b.ascFactorial k := by
  rw [Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range]
  exact prod_le_prod' (fun _ _ => Nat.add_le_add_right h _)

theorem factorial_pair (d r : ℕ) (hr : r ≤ d) :
    d.factorial * d.factorial ≤ (d-r).factorial * (d+r).factorial := by
  have ht := Nat.factorial_mul_ascFactorial (d-r) r
  rw [Nat.sub_add_cancel hr] at ht
  have he := Nat.mul_le_mul_left (d-r).factorial (rising_mono
    (Nat.add_le_add_right (Nat.sub_le d r) 1) r)
  rw [ht] at he
  rw [←Nat.factorial_mul_ascFactorial d r, mul_left_comm]
  exact Nat.mul_le_mul_left _ he

theorem squareProduct (d : ℕ) (i : Fin d) :
    (∏ j ∈ univ.erase i, ((j.val:ℝ)+1)^2) ≤
      2 * ∏ j ∈ univ.erase i, |((i.val:ℝ)+1)^2-((j.val:ℝ)+1)^2| := by
  let a := i.val
  let v (j : Fin d) := (j.val:ℝ)+1
  have hv : (∏ j, v j) = d.factorial := by
    have h := Fin.prod_univ_eq_prod_range (fun j => j+1) d
    rw [prod_range_add_one_eq_factorial] at h
    unfold v
    exact_mod_cast h
  have h1 : (∏ j ∈ univ.erase i, |v i - v j|) =
      (a.factorial:ℝ) * (d-1-a).factorial := by
    simpa [v,a,add_comm] using prod_affineGrid_erase_abs_sub_eq 1 1
      (by norm_num : (0:ℝ) ≤ 1) i
  have h2 : ((a+1).factorial:ℝ) * (∏ j, (v i+v j)) = (a+1+d).factorial := by
    have ht := Nat.factorial_mul_ascFactorial (a+1) d
    rw [Nat.ascFactorial_eq_prod_range,←Fin.prod_univ_eq_prod_range] at ht
    have he : ∀ j : Fin d, v i+v j = ((a+1+1+j.val:ℕ):ℝ) := by
      intro j; unfold v a; push_cast; ring
    simp_rw [he]
    exact_mod_cast ht
  have h3 : (∏ j ∈ univ.erase i, |v i ^ 2-v j ^ 2|) =
      (a.factorial:ℝ) * (d-1-a).factorial * ∏ j ∈ univ.erase i, (v i+v j) := by
    rw [←h1,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by unfold v; positivity : 0 ≤ v i+v j),mul_comm]
  change (∏ j ∈ univ.erase i, v j^2) ≤ 2 * ∏ j ∈ univ.erase i, |v i^2 - v j^2|
  apply le_of_mul_le_mul_right _ (by unfold v; positivity : 0 < v i^2)
  rw [← Finset.prod_erase_mul univ (fun j => v i + v j) (mem_univ i),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h2
  rw [h3,Finset.prod_pow,←mul_pow,Finset.prod_erase_mul _ v (mem_univ i),hv]
  have hp : (d.factorial:ℝ) * d.factorial ≤ (d-1-a).factorial * ((a+1+d).factorial:ℝ) := by
    have hp' := factorial_pair d (a+1) i.isLt
    rw [Nat.add_comm d,show d-(a+1) = d-1-a by omega] at hp'
    exact_mod_cast hp'
  change (↑d.factorial:ℝ)^2 ≤ _ * ((a:ℝ)+1)^2
  change ((a:ℝ)+1) * a.factorial * (_ * ((a:ℝ)+1+((a:ℝ)+1))) = _ at h2
  linarith only [hp, congrArg (fun t : ℝ => (↑(d-1-a).factorial:ℝ)*t) h2]

end KacChapterSeven
