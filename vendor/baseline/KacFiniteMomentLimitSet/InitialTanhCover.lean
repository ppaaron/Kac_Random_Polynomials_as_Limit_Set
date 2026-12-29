import KacFiniteMomentLimitSet.InitialAnnulusBudgets

set_option autoImplicit false

open Finset Set Polynomial KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem initial_tanh_window_subset_compact_annuli (u₀ : ℕ) {T : ℝ}
    (hT : 1 ≤ 3 * Real.log T) :
    Icc 0 (Real.tanh (3 * Real.log T)) ⊆
      Icc 0 (Real.exp (-(1 / (2 : ℝ) ^ u₀))) ∪
      ⋃ u ∈ Finset.Icc u₀ (shallowUpperDyadicIndex (3 * Real.log T)),
        (fun t : ℝ => Real.exp (-t)) '' Icc (1 / (2 : ℝ) ^ u) (2 / (2 : ℝ) ^ u) := by
  intro y hy
  by_cases hCompact : y ≤ Real.exp (-(1 / (2 : ℝ) ^ u₀))
  · exact Or.inl ⟨hy.1, hCompact⟩
  have hyPos : 0 < y := (Real.exp_pos _).trans (lt_of_not_ge hCompact)
  let t := -Real.log y
  have hLogY := Real.log_lt_log (Real.exp_pos (-(1 / (2 : ℝ) ^ u₀))) (lt_of_not_ge hCompact)
  rw [Real.log_exp] at hLogY
  have htHi : t < 1 / (2 : ℝ) ^ u₀ := by dsimp only [t]; linarith only [hLogY]
  have htOne : t ≤ 1 := htHi.le.trans ((div_le_one (by positivity : (0 : ℝ) < 2 ^ u₀)).mpr
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hLogB := Real.log_le_log hyPos hy.2
  have hB := (sparseLogCoordinate_scale_bounds hT).1
  have htLo : 1 / (2 : ℝ) ^ (shallowUpperDyadicIndex (3 * Real.log T)) ≤ t := by
    have hLower := inverse_dyadic_power_le_exp (shallowUpperDyadicIndex_log_lower (3 * Real.log T))
    dsimp only [t, sparseLogCoordinate] at *
    linarith only [hLower, hB, hLogB]
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp
    (Icc_subset_finite_dyadic_log_annuli _ ⟨htLo, htOne⟩)
  obtain ⟨huR, hut⟩ := Set.mem_iUnion.mp hu
  have hu₀ : u₀ ≤ u := by
    by_contra h
    have huLe : u ≤ u₀ := by omega
    have hPow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) huLe
    have hInv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ u) hPow
    linarith only [htHi, hut.1, hInv]
  refine Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
    ⟨Finset.mem_Icc.mpr ⟨hu₀, by have h := Finset.mem_range.mp huR; omega⟩, t, hut, ?_⟩⟩)
  dsimp only [t]
  rw [neg_neg, Real.exp_log hyPos]

theorem initial_tanh_root_count_le_compact_annuli
    (α : Bool → ℕ → ℝ) (ξ : ℕ → ℝ) (n u₀ : ℕ) {T : ℝ}
    (hT : 1 ≤ 3 * Real.log T) :
    (∑ σ : Bool, realRootCount (kacPolynomial (fun i => α σ i * ξ i) n)
      (Icc 0 (Real.tanh (3 * Real.log T)))) ≤
      (∑ σ : Bool, realRootCount (kacPolynomial (fun i => α σ i * ξ i) n)
        (Icc 0 (Real.exp (-(1 / (2 : ℝ) ^ u₀))))) +
      ∑ s ∈ initialWindowRows u₀ T, dyadicShallowAnnulusCount α ξ n s := by
  classical
  rw [initialWindowRows, Finset.sum_product, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  let P := kacPolynomial (fun i => α σ i * ξ i) n
  refine (realRootCount_mono P (initial_tanh_window_subset_compact_annuli u₀ hT)).trans ?_
  exact (realRootCount_union_le P _ _).trans (Nat.add_le_add_left
    (realRootCount_union_finset_le_sum P _ _) _)

theorem initial_compact_radius_geometry (u₀ : ℕ) :
    0 < 1 / (4 * (2 : ℝ) ^ u₀) ∧
    0 < Real.exp (-(1 / (2 : ℝ) ^ u₀)) ∧
    Real.exp (-(1 / (2 : ℝ) ^ u₀)) < Real.exp (-2 * (1 / (4 * (2 : ℝ) ^ u₀))) := by
  refine ⟨by positivity, Real.exp_pos _, Real.exp_lt_exp.mpr ?_⟩
  have hPow : 0 < (2 : ℝ) ^ u₀ := by positivity
  have hInv : 0 < 1 / (2 : ℝ) ^ u₀ := by positivity
  have hEq : 2 * (1 / (4 * (2 : ℝ) ^ u₀)) = (1 / (2 : ℝ) ^ u₀) / 2 := by
    field_simp
    <;> norm_num
  linarith only [hEq, hInv]

end KacFiniteMomentLimitSet
