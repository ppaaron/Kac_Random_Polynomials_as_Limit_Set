import KacFiniteMomentLimitSet.SamplingKernelBudget

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem finite_exponential_distance_sum (S : Finset ℕ) (u : ℕ) {b : ℝ} (hb : 0 < b) :
    (∑ k ∈ S, Real.exp (-b * |(u : ℝ) - (k : ℝ)|)) ≤ 1 + 2 / b := by
  let N := u + S.sup id + 1
  have hu : u < N := by dsimp only [N]; omega
  have hSN : S ⊆ Finset.range N := by
    intro k hk
    have hK : k ≤ S.sup id := Finset.le_sup (f := id) hk
    exact Finset.mem_range.mpr (by dsimp only [N]; omega)
  have hFull := exponential_sampling_row_budget (i := (⟨u, hu⟩ : Fin N)) hb
  have hEq : (∑ k : Fin N, Real.exp (-b * |(u : ℝ) - (k.val : ℝ)|)) =
      ∑ k ∈ Finset.range N, Real.exp (-b * |(u : ℝ) - (k : ℝ)|) :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (-b * |(u : ℝ) - (k : ℝ)|)) N
  rw [hEq] at hFull
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSN (fun _ _ _ => (Real.exp_pos _).le)).trans hFull

noncomputable def geometricBlockWeight (b : ℝ) (u k : ℕ) : ℝ :=
  (1 / (8 * (1 + 2 / b))) * Real.exp (-b * |(u : ℝ) - (k : ℝ)|)

theorem geometricBlockWeight_pos {b : ℝ} (hb : 0 < b) (u k : ℕ) : 0 < geometricBlockWeight b u k := by
  unfold geometricBlockWeight
  positivity

theorem geometricBlockWeight_comm (b : ℝ) (u k : ℕ) : geometricBlockWeight b u k = geometricBlockWeight b k u := by
  unfold geometricBlockWeight
  rw [abs_sub_comm]

theorem geometricBlockWeight_row_sum {b : ℝ} (hb : 0 < b) (S : Finset ℕ) (u : ℕ) :
    (∑ k ∈ S, geometricBlockWeight b u k) ≤ 1 / 8 := by
  dsimp only [geometricBlockWeight]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (1 / (8 * (1 + 2 / b))) * (1 + 2 / b) :=
      mul_le_mul_of_nonneg_left (finite_exponential_distance_sum S u hb) (by positivity)
    _ = _ := by
      have hDen : 0 < 1 + 2 / b := by positivity
      field_simp

theorem geometricBlockWeight_signed_column_sum {b : ℝ} (hb : 0 < b) (S : Finset (Bool × ℕ)) (k : ℕ) :
    (∑ r ∈ S, geometricBlockWeight b r.2 k) ≤ 1 / 4 := by
  classical
  let U := S.image Prod.snd
  have hSub : S ⊆ (Finset.univ : Finset Bool) ×ˢ U := by
    intro r hr
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hr⟩
  calc
    _ ≤ ∑ r ∈ (Finset.univ : Finset Bool) ×ˢ U, geometricBlockWeight b r.2 k :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => (geometricBlockWeight_pos hb _ _).le)
    _ = 2 * ∑ u ∈ U, geometricBlockWeight b k u := by
      rw [Finset.sum_product]
      simp only [geometricBlockWeight_comm b _ k, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      norm_num
    _ ≤ 2 * (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left (geometricBlockWeight_row_sum hb U k) (by norm_num)
    _ = _ := by norm_num

end KacFiniteMomentLimitSet
