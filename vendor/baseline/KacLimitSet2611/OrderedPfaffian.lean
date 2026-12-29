import Mathlib

/-! Recursive expansion of a Pfaffian along its first row, using a list
to keep the order of the remaining indices. -/

open scoped BigOperators

namespace KacLimitSet2611

noncomputable def orderedPfaffian {α : Type*} (K : α → α → ℝ) (s : List α) : ℝ :=
  match s with
  | [] => 1
  | x :: t =>
    ∑ i : Fin t.length, (-1 : ℝ)^i.val * K x (t.get i) * orderedPfaffian K (t.eraseIdx i.val)
termination_by s.length
decreasing_by
  have hn := List.length_eraseIdx_le (l := t) (i := i.val)
  simp only [List.length_cons]
  omega

theorem orderedPfaffian_nil {α : Type*} (K : α → α → ℝ) :
    orderedPfaffian K [] = 1 := by rw [orderedPfaffian]

theorem orderedPfaffian_cons {α : Type*} (K : α → α → ℝ) (x : α) (t : List α) :
    orderedPfaffian K (x :: t) =
      ∑ i : Fin t.length, (-1 : ℝ)^i.val * K x (t.get i) * orderedPfaffian K (t.eraseIdx i.val) := by
  rw [orderedPfaffian]

theorem orderedPfaffian_singleton {α : Type*} (K : α → α → ℝ) (x : α) :
    orderedPfaffian K [x] = 0 := by
  rw [orderedPfaffian_cons]
  simp

theorem orderedPfaffian_pair {α : Type*} (K : α → α → ℝ) (x y : α) :
    orderedPfaffian K [x,y] = K x y := by
  rw [orderedPfaffian_cons]
  simp [orderedPfaffian_nil]

end KacLimitSet2611
