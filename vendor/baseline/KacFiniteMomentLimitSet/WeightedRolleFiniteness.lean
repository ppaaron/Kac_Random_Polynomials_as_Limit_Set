import KacFiniteMomentLimitSet.FirstOrderRootLoss

set_option autoImplicit false

open Set Finset

namespace KacFiniteMomentLimitSet

private theorem root_finset_le_of_first_order {f g w v : ℝ → ℝ} {a b : ℝ}
    (hG : {x | x ∈ Icc a b ∧ g x = 0}.Finite)
    (hD : ∀ x ∈ Icc a b, HasDerivAt (fun t => w t * f t) (v x * g x) x)
    (hv : ∀ x ∈ Icc a b, v x ≠ 0) (S : Finset ℝ)
    (hS : ∀ x ∈ S, x ∈ Icc a b ∧ f x = 0) :
    S.card ≤ {x | x ∈ Icc a b ∧ g x = 0}.ncard + 1 := by
  classical
  by_cases hEmpty : S.card = 0
  · omega
  have hEq : S.card = (S.card - 1) + 1 := by omega
  let z := S.orderEmbOfFin hEq
  have hz (i : Fin ((S.card - 1) + 1)) := hS (z i) (S.orderEmbOfFin_mem hEq i)
  obtain ⟨r, hr, hrI, hrZero⟩ := exists_ordered_local_derivative_zeros hD z.strictMono
    (fun i => (hz i).1) (fun i => by rw [(hz i).2, mul_zero])
  let U : Finset ℝ := univ.image r
  have hUCard : U.card = S.card - 1 := by
    dsimp only [U]
    rw [card_image_of_injective _ hr.injective, card_univ, Fintype.card_fin]
  have hSub : (U : Set ℝ) ⊆ {x | x ∈ Icc a b ∧ g x = 0} := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hrI i, (mul_eq_zero.mp (hrZero i)).resolve_left (hv (r i) (hrI i))⟩
  have hCount := Set.ncard_le_ncard hSub hG
  rw [Set.ncard_coe_finset, hUCard] at hCount
  omega

theorem finite_roots_of_first_order {f g w v : ℝ → ℝ} {a b : ℝ}
    (hG : {x | x ∈ Icc a b ∧ g x = 0}.Finite)
    (hD : ∀ x ∈ Icc a b, HasDerivAt (fun t => w t * f t) (v x * g x) x)
    (hv : ∀ x ∈ Icc a b, v x ≠ 0) :
    {x | x ∈ Icc a b ∧ f x = 0}.Finite := by
  classical
  by_contra hF
  obtain ⟨S, hSub, hFinite, hCard⟩ := Set.Infinite.exists_subset_ncard_eq hF
    ({x | x ∈ Icc a b ∧ g x = 0}.ncard + 2)
  have hBound := root_finset_le_of_first_order hG hD hv hFinite.toFinset
    (fun x hx => hSub (hFinite.mem_toFinset.mp hx))
  rw [← Set.ncard_eq_toFinset_card S hFinite, hCard] at hBound
  omega

theorem first_order_finite_and_root_loss {f g w v : ℝ → ℝ} {a b : ℝ}
    (hG : {x | x ∈ Icc a b ∧ g x = 0}.Finite)
    (hD : ∀ x ∈ Icc a b, HasDerivAt (fun t => w t * f t) (v x * g x) x)
    (hv : ∀ x ∈ Icc a b, v x ≠ 0) :
    {x | x ∈ Icc a b ∧ f x = 0}.Finite ∧
      {x | x ∈ Icc a b ∧ f x = 0}.ncard ≤ {x | x ∈ Icc a b ∧ g x = 0}.ncard + 1 := by
  have hF := finite_roots_of_first_order hG hD hv
  exact ⟨hF, first_order_distinct_root_loss hF hG hD hv⟩

theorem iterated_first_order_finite_and_root_loss (f : ℕ → ℝ → ℝ)
    (w v : ℕ → ℝ → ℝ) {a b : ℝ} {k : ℕ}
    (hFinal : {x | x ∈ Icc a b ∧ f k x = 0}.Finite)
    (hD : ∀ j < k, ∀ x ∈ Icc a b,
      HasDerivAt (fun t => w j t * f j t) (v j x * f (j + 1) x) x)
    (hv : ∀ j < k, ∀ x ∈ Icc a b, v j x ≠ 0) :
    (∀ j ≤ k, {x | x ∈ Icc a b ∧ f j x = 0}.Finite) ∧
      {x | x ∈ Icc a b ∧ f 0 x = 0}.ncard ≤ {x | x ∈ Icc a b ∧ f k x = 0}.ncard + k := by
  have hFinite : ∀ j ≤ k, {x | x ∈ Icc a b ∧ f j x = 0}.Finite := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hFinal
    | of_succ j hj ih => exact finite_roots_of_first_order ih (hD j hj) (hv j hj)
  exact ⟨hFinite, iterated_first_order_distinct_root_loss f w v hFinite hD hv⟩

end KacFiniteMomentLimitSet
