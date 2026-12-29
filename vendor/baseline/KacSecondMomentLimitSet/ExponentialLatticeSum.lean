import KacFiniteMomentLimitSet.GeometricBlockWeights

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem exists_nonnegative_lattice_center {L : ℝ} (hL : 0 < L) (c : ℝ) :
    ∃ u : ℕ, ∀ k : ℕ, L * |(u : ℝ) - (k : ℝ)| ≤ |c - L * (k : ℝ)| + L := by
  by_cases hc : 0 ≤ c
  · let u := ⌊c / L⌋₊
    have hLo : (u : ℝ) * L ≤ c := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hc hL.le))
    have hHi : c ≤ ((u : ℝ) + 1) * L :=
      ((div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (c / L))).le
    have hNear : |(u : ℝ) * L - c| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨u, ?_⟩
    intro k
    calc
      _ = |L * ((u : ℝ) - (k : ℝ))| := by rw [abs_mul, abs_of_pos hL]
      _ = |(u : ℝ) * L - L * (k : ℝ)| := by congr 1; ring
      _ = |((u : ℝ) * L - c) + (c - L * (k : ℝ))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith only [hNear]
  · have hc' : c ≤ 0 := (lt_of_not_ge hc).le
    refine ⟨0, ?_⟩
    intro k
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hNeg : c - L * (k : ℝ) ≤ 0 := by nlinarith
    simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hk, abs_of_nonpos hNeg]
    linarith only [hc', hL]

theorem finite_exponential_lattice_sum (S : Finset ℕ) {b L : ℝ}
    (hb : 0 < b) (hL : 0 < L) (c : ℝ) :
    (∑ k ∈ S, Real.exp (-b * |c - L * (k : ℝ)|)) ≤
      Real.exp (b * L) * (1 + 2 / (b * L)) := by
  obtain ⟨u, hu⟩ := exists_nonnegative_lattice_center hL c
  have hOne (k : ℕ) : Real.exp (-b * |c - L * (k : ℝ)|) ≤
      Real.exp (b * L) * Real.exp (-(b * L) * |(u : ℝ) - (k : ℝ)|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hu k, hb]
  calc
    _ ≤ ∑ k ∈ S, Real.exp (b * L) * Real.exp (-(b * L) * |(u : ℝ) - (k : ℝ)|) :=
      Finset.sum_le_sum (fun k _ => hOne k)
    _ = Real.exp (b * L) * ∑ k ∈ S, Real.exp (-(b * L) * |(u : ℝ) - (k : ℝ)|) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (KacFiniteMomentLimitSet.finite_exponential_distance_sum S u (mul_pos hb hL)) (Real.exp_pos _).le

theorem signed_finite_exponential_lattice_sum (S : Finset (Bool × ℕ)) {b L : ℝ}
    (hb : 0 < b) (hL : 0 < L) (c : ℝ) :
    (∑ r ∈ S, Real.exp (-b * |c - L * (r.2 : ℝ)|)) ≤
      2 * Real.exp (b * L) * (1 + 2 / (b * L)) := by
  classical
  let U := S.image Prod.snd
  have hSub : S ⊆ (Finset.univ : Finset Bool) ×ˢ U :=
    fun r hr => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hr⟩
  calc
    _ ≤ ∑ r ∈ (Finset.univ : Finset Bool) ×ˢ U, Real.exp (-b * |c - L * (r.2 : ℝ)|) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => (Real.exp_pos _).le)
    _ = 2 * ∑ k ∈ U, Real.exp (-b * |c - L * (k : ℝ)|) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      norm_num
    _ ≤ 2 * (Real.exp (b * L) * (1 + 2 / (b * L))) :=
      mul_le_mul_of_nonneg_left (finite_exponential_lattice_sum U hb hL c) (by norm_num)
    _ = _ := by ring

end KacSecondMomentLimitSet
