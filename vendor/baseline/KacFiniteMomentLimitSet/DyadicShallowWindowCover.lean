import KacFiniteMomentLimitSet.FiniteMomentAnnulusCountTail

set_option autoImplicit false

open Finset Set Polynomial KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def middleShallowIndices (T : ℝ) (R : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (R + 1)).filter (fun u => T ^ 3 ≤ (2 : ℝ) ^ u)

noncomputable def middleShallowRows (T : ℝ) (R : ℕ) : Finset (Bool × ℕ) :=
  (Finset.univ : Finset Bool) ×ˢ middleShallowIndices T R

theorem middleShallowRows_subset (T : ℝ) (R : ℕ) :
    middleShallowRows T R ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range (R + 1) := by
  intro s hs
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp (Finset.mem_product.mp hs).2).1⟩

theorem middleShallowRows_scale {T : ℝ} {R : ℕ} {s : Bool × ℕ}
    (hs : s ∈ middleShallowRows T R) : T ^ 3 ≤ (2 : ℝ) ^ s.2 :=
  (Finset.mem_filter.mp (Finset.mem_product.mp hs).2).2

theorem Icc_subset_finite_dyadic_log_annuli (R : ℕ) :
    Icc (1 / (2 : ℝ) ^ R) 1 ⊆
      ⋃ u ∈ Finset.range (R + 1), Icc (1 / (2 : ℝ) ^ u) (2 / (2 : ℝ) ^ u) := by
  induction R with
  | zero =>
      intro x hx
      refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by simp, ?_⟩⟩
      norm_num at hx
      rw [hx]
      norm_num
  | succ R ih =>
      intro x hx
      by_cases hOld : 1 / (2 : ℝ) ^ R ≤ x
      · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (ih ⟨hOld, hx.2⟩)
        obtain ⟨huR, huX⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨
          Finset.mem_range.mpr (by have h := Finset.mem_range.mp huR; omega), huX⟩⟩
      · have hUpper : 1 / (2 : ℝ) ^ R = 2 / (2 : ℝ) ^ (R + 1) := by
          rw [pow_succ]
          field_simp
        refine Set.mem_iUnion.mpr ⟨R + 1, Set.mem_iUnion.mpr ⟨by simp, hx.1, ?_⟩⟩
        exact (le_of_not_ge hOld).trans_eq hUpper

theorem shallow_log_window_subset_dyadic_annuli {T : ℝ} (hT : 1 ≤ T) (R : ℕ) :
    (fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ R) (1 / T ^ 4) ⊆
      ⋃ u ∈ middleShallowIndices T R,
        (fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ u) (2 / (2 : ℝ) ^ u) := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hOne : 1 ≤ T ^ 4 := one_le_pow₀ hT
  have hPower : T ^ 3 ≤ T ^ 4 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hT (pow_nonneg hTpos.le 3)
  rintro y ⟨x, hx, rfl⟩
  have hxOne : x ≤ 1 := hx.2.trans ((div_le_one (pow_pos hTpos 4)).mpr hOne)
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (Icc_subset_finite_dyadic_log_annuli R ⟨hx.1, hxOne⟩)
  obtain ⟨huR, huX⟩ := Set.mem_iUnion.mp hu
  have hScale : T ^ 3 ≤ (2 : ℝ) ^ u := hPower.trans
    (le_of_one_div_le_one_div (pow_pos (by norm_num : (0 : ℝ) < 2) u) (huX.1.trans hx.2))
  exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨huR, hScale⟩,
    ⟨x, huX, rfl⟩⟩⟩

theorem root_count_shallow_log_window_le_annuli (P : Polynomial ℝ) {T : ℝ}
    (hT : 1 ≤ T) (R : ℕ) :
    realRootCount P ((fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ R) (1 / T ^ 4)) ≤
      ∑ u ∈ middleShallowIndices T R,
        realRootCount P ((fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ u) (2 / (2 : ℝ) ^ u)) :=
  (realRootCount_mono P (shallow_log_window_subset_dyadic_annuli hT R)).trans
    (realRootCount_union_finset_le_sum P _ _)

theorem signed_root_count_shallow_log_window_le_annuli
    (α : Bool → ℕ → ℝ) (ξ : ℕ → ℝ) (n : ℕ) {T : ℝ} (hT : 1 ≤ T) (R : ℕ) :
    (∑ σ : Bool, realRootCount (kacPolynomial (fun i => α σ i * ξ i) n)
      ((fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ R) (1 / T ^ 4))) ≤
      ∑ s ∈ middleShallowRows T R, dyadicShallowAnnulusCount α ξ n s := by
  rw [middleShallowRows, Finset.sum_product]
  apply Finset.sum_le_sum
  intro σ _
  exact root_count_shallow_log_window_le_annuli _ hT R

end KacFiniteMomentLimitSet
