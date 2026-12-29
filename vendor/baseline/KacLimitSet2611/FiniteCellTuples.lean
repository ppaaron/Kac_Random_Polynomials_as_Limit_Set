import Mathlib

/-! Counting ordered tuples whose entries are assigned to distinct cells. -/

open scoped BigOperators

namespace KacLimitSet2611

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem sum_card_cell_fiber_products (s : α → β) (k : ℕ) :
    (∑ j : Fin k ↪ β, ∏ i, Fintype.card {x : α // s x = j i}) =
      Fintype.card {f : Fin k → α // Function.Injective (s ∘ f)} := by
  classical
  let T := {f : Fin k → α // Function.Injective (s ∘ f)}
  let p (f : T) : Fin k ↪ β := ⟨s ∘ f.val, f.property⟩
  have e (j : Fin k ↪ β) : {f : T // p f = j} ≃ (∀ i, {x : α // s x = j i}) := by
    refine ⟨fun f i => ⟨f.val.val i, DFunLike.congr_fun f.property i⟩,
      fun f => ⟨⟨fun i => (f i).val, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro i l h
      exact j.injective ((f i).property.symm.trans (h.trans (f l).property))
    · ext i
      exact (f i).property
    · intro f
      apply Subtype.ext
      apply Subtype.ext
      rfl
    · intro f
      funext i
      apply Subtype.ext
      rfl
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv p)
  rw [Fintype.card_sigma] at h
  change _ = Fintype.card T
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_congr (e j), Fintype.card_pi]

theorem sum_card_cell_fiber_products_le_descFactorial (s : α → β) (k : ℕ) :
    (∑ j : Fin k ↪ β, ∏ i, Fintype.card {x : α // s x = j i}) ≤ (Fintype.card α).descFactorial k := by
  classical
  rw [sum_card_cell_fiber_products]
  let f (a : {f : Fin k → α // Function.Injective (s ∘ f)}) : Fin k ↪ α :=
    ⟨a.val, fun _ _ h => a.property (congrArg s h)⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg Function.Embedding.toFun h)
  exact (Fintype.card_le_of_injective f hf).trans_eq (by simp)

theorem sum_card_cell_fiber_products_eq_descFactorial (s : α → β) (hs : Function.Injective s) (k : ℕ) :
    (∑ j : Fin k ↪ β, ∏ i, Fintype.card {x : α // s x = j i}) = (Fintype.card α).descFactorial k := by
  classical
  rw [sum_card_cell_fiber_products]
  let e : {f : Fin k → α // Function.Injective (s ∘ f)} ≃ (Fin k ↪ α) :=
    ⟨fun f => ⟨f.val, fun _ _ h => f.property (congrArg s h)⟩,
      fun f => ⟨f, hs.comp f.injective⟩,
      fun f => Subtype.ext rfl, fun f => Function.Embedding.ext (fun _ => rfl)⟩
  rw [Fintype.card_congr e]
  simp

end KacLimitSet2611
