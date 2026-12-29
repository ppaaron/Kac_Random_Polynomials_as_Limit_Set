import Mathlib

/-! Products of distances on a finite affine grid are explicit factorials. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem prod_range_erase_abs_sub_eq_factorials (d i : ℕ) (hi : i < d) :
    (∏ j ∈ (range d).erase i, |(i:ℝ)-(j:ℝ)|) =
      (i.factorial:ℝ)*((d-1-i).factorial:ℝ) := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hik : i=k
    · subst i
      have hset : (range (k+1)).erase k=range k := by
        ext j
        simp only [mem_erase,mem_range]
        omega
      rw [hset,show k+1-1-k=0 by omega,Nat.factorial_zero,Nat.cast_one,mul_one]
      calc
        _ = ∏ j ∈ range k, (((k-1-j:ℕ):ℝ)+1) := by
          apply prod_congr rfl
          intro j hj
          have hj' : j < k := mem_range.mp hj
          rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj'.le)),←Nat.cast_sub hj'.le,
            ←show k-1-j+1=k-j by omega,Nat.cast_add,Nat.cast_one]
        _ = ∏ j ∈ range k, ((j:ℝ)+1) := prod_range_reflect (fun j : ℕ => (j:ℝ)+1) k
        _ = _ := by exact_mod_cast prod_range_add_one_eq_factorial k
    · have hi' : i<k := by omega
      have hset : (range (k+1)).erase i=insert k ((range k).erase i) := by
        ext j
        simp only [mem_erase,mem_insert,mem_range]
        omega
      have hk : k∉(range k).erase i := fun h => (lt_irrefl k) (mem_range.mp (mem_erase.mp h).2)
      have ha : |(i:ℝ)-(k:ℝ)| = ((k-1-i:ℕ):ℝ)+1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hi'.le))]
        have he : k-1-i+1=k-i := by omega
        rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,he,Nat.cast_sub hi'.le]
        ring
      rw [hset,prod_insert hk,ih hi',ha,show k+1-1-i=(k-1-i)+1 by omega,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem prod_affineGrid_erase_abs_sub_eq {d : ℕ} (a step : ℝ) (hstep : 0 ≤ step) (i : Fin d) :
    (∏ j ∈ (univ : Finset (Fin d)).erase i, |(a+step*(i.val:ℝ))-(a+step*(j.val:ℝ))|) =
      step^(d-1)*(i.val.factorial:ℝ)*((d-1-i.val).factorial:ℝ) := by
  let S := (univ : Finset (Fin d)).erase i
  have hmap : (univ : Finset (Fin d)).map Fin.valEmbedding=range d := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,_,hx⟩ := mem_map.mp hj
      exact mem_range.mpr (hx ▸ x.isLt)
    · intro hj
      exact mem_map.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩
  have he : S.map Fin.valEmbedding=(range d).erase i.val := by
    unfold S
    rw [map_erase,hmap]
    rfl
  have hc : S.card=d-1 := by simp [S]
  calc
    _ = ∏ j ∈ S, step*|(i.val:ℝ)-(j.val:ℝ)| := by
      apply prod_congr rfl
      intro j _
      rw [show a+step*(i.val:ℝ)-(a+step*(j.val:ℝ))=step*((i.val:ℝ)-(j.val:ℝ)) by ring,
        abs_mul,abs_of_nonneg hstep]
    _ = step^(d-1)*(∏ j ∈ S.map Fin.valEmbedding, |(i.val:ℝ)-(j:ℝ)|) := by
      rw [prod_mul_distrib,prod_const,hc,prod_map]
      rfl
    _ = _ := by rw [he,prod_range_erase_abs_sub_eq_factorials _ _ i.isLt]; ring

end KacLimitSet2611
