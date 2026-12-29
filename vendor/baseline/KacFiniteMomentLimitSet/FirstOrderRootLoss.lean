import KacFiniteMomentLimitSet.LocalOrderedRolle

set_option autoImplicit false

open Finset Set

namespace KacFiniteMomentLimitSet

theorem first_order_distinct_root_loss {f g w v : ℝ → ℝ} {a b : ℝ}
    (hF : {x | x ∈ Icc a b ∧ f x = 0}.Finite)
    (hG : {x | x ∈ Icc a b ∧ g x = 0}.Finite)
    (hD : ∀ x ∈ Icc a b, HasDerivAt (fun t => w t * f t) (v x * g x) x)
    (hv : ∀ x ∈ Icc a b, v x ≠ 0) :
    {x | x ∈ Icc a b ∧ f x = 0}.ncard ≤ {x | x ∈ Icc a b ∧ g x = 0}.ncard + 1 := by
  classical
  let S := hF.toFinset
  by_cases hS : S.card = 0
  · rw [Set.ncard_eq_toFinset_card _ hF]
    change S.card ≤ _
    rw [hS]
    omega
  have hEq : S.card = (S.card - 1) + 1 := by omega
  let z := S.orderEmbOfFin hEq
  have hzS (i : Fin ((S.card - 1) + 1)) : z i ∈ S := S.orderEmbOfFin_mem hEq i
  have hzI (i : Fin ((S.card - 1) + 1)) : z i ∈ Icc a b := (hF.mem_toFinset.mp (hzS i)).1
  have hzZero (i : Fin ((S.card - 1) + 1)) : w (z i) * f (z i) = 0 := by
    rw [(hF.mem_toFinset.mp (hzS i)).2, mul_zero]
  obtain ⟨r, hr, hrI, hrZero⟩ := exists_ordered_local_derivative_zeros hD z.strictMono hzI hzZero
  let T : Finset ℝ := univ.image r
  have hTCard : T.card = S.card - 1 := by
    dsimp only [T]
    rw [card_image_of_injective _ hr.injective, card_univ, Fintype.card_fin]
  have hSub : (T : Set ℝ) ⊆ {x | x ∈ Icc a b ∧ g x = 0} := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨hrI i, (mul_eq_zero.mp (hrZero i)).resolve_left (hv (r i) (hrI i))⟩
  have hCard := Set.ncard_le_ncard hSub hG
  rw [Set.ncard_coe_finset, hTCard] at hCard
  rw [Set.ncard_eq_toFinset_card _ hF]
  change S.card ≤ _
  omega

theorem iterated_first_order_distinct_root_loss (f : ℕ → ℝ → ℝ)
    (w v : ℕ → ℝ → ℝ) {a b : ℝ} {k : ℕ}
    (hFinite : ∀ j ≤ k, {x | x ∈ Icc a b ∧ f j x = 0}.Finite)
    (hD : ∀ j < k, ∀ x ∈ Icc a b,
      HasDerivAt (fun t => w j t * f j t) (v j x * f (j + 1) x) x)
    (hv : ∀ j < k, ∀ x ∈ Icc a b, v j x ≠ 0) :
    {x | x ∈ Icc a b ∧ f 0 x = 0}.ncard ≤ {x | x ∈ Icc a b ∧ f k x = 0}.ncard + k := by
  induction k with
  | zero => simp only [Nat.add_zero, le_refl]
  | succ k ih =>
    have hFirst := ih (fun j hj => hFinite j (by omega)) (fun j hj => hD j (by omega))
      (fun j hj => hv j (by omega))
    have hLast := first_order_distinct_root_loss (hFinite k (by omega)) (hFinite (k + 1) le_rfl)
      (hD k (by omega)) (hv k (by omega))
    omega

end KacFiniteMomentLimitSet
