import Mathlib

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exists_ordered_local_derivative_zeros {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hD : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) {z : Fin (n + 1) → ℝ} (hz : StrictMono z)
    (hI : ∀ i, z i ∈ Icc a b) (hZero : ∀ i, f (z i) = 0) :
    ∃ w : Fin n → ℝ, StrictMono w ∧ (∀ i, w i ∈ Icc a b) ∧ (∀ i, g (w i) = 0) := by
  have hZ (i : Fin n) : z i.castSucc < z i.succ := hz (by exact Nat.lt_succ_self i.val)
  have hCont : ContinuousOn f (Icc a b) := fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hW (i : Fin n) : ∃ w ∈ Ioo (z i.castSucc) (z i.succ), g w = 0 := by
    apply exists_hasDerivAt_eq_zero (hZ i)
      (hCont.mono (Icc_subset_Icc (hI i.castSucc).1 (hI i.succ).2)) ((hZero _).trans (hZero _).symm)
    intro x hx
    exact hD x ⟨(hI i.castSucc).1.trans hx.1.le, hx.2.le.trans (hI i.succ).2⟩
  choose w hw hg using hW
  refine ⟨w, ?_, ?_, hg⟩
  · intro i j hij
    have hStep : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
    exact (hw i).2.trans_le ((hz.monotone hStep).trans (hw j).1.le)
  · intro i
    exact ⟨(hI i.castSucc).1.trans (hw i).1.le, (hw i).2.le.trans (hI i.succ).2⟩

theorem exists_ordered_local_derivative_ladder_zeros (g : ℕ → ℝ → ℝ)
    {q h : ℕ} {a b : ℝ} (hD : ∀ k < q, ∀ x ∈ Icc a b, HasDerivAt (g k) (g (k + 1) x) x)
    {z : Fin h → ℝ} (hz : StrictMono z) (hI : ∀ i, z i ∈ Icc a b) (hZero : ∀ i, g 0 (z i) = 0)
    (hq : q ≤ h) :
    ∃ w : Fin (h - q) → ℝ, StrictMono w ∧ (∀ i, w i ∈ Icc a b) ∧ (∀ i, g q (w i) = 0) := by
  induction q with
  | zero => exact ⟨z, hz, hI, hZero⟩
  | succ q ih =>
    obtain ⟨w, hw, hWI, hWZero⟩ := ih (fun k hk => hD k (by omega)) (by omega)
    have hEq : h - q = (h - (q + 1)) + 1 := by omega
    let u (i : Fin ((h - (q + 1)) + 1)) := w (Fin.cast hEq.symm i)
    have hU : StrictMono u := fun _ _ hij => hw (by exact hij)
    exact exists_ordered_local_derivative_zeros (hD q (by omega)) hU
      (fun i => hWI (Fin.cast _ i)) (fun i => hWZero (Fin.cast _ i))

theorem local_root_finset_factorial_bound
    (g : ℕ → ℝ → ℝ) (S : Finset ℝ) {a b B x : ℝ}
    (hD : ∀ k < S.card, ∀ t ∈ Icc a b, HasDerivAt (g k) (g (k + 1) t) t)
    (hx : x ∈ Icc a b) (hS : ∀ r ∈ S, r ∈ Icc a b) (hZero : ∀ r ∈ S, g 0 r = 0)
    (hB : 0 ≤ B) (hBound : ∀ t ∈ Icc a b, |g S.card t| ≤ B) :
    |g 0 x| ≤ B * (b - a) ^ S.card / (S.card.factorial : ℝ) := by
  classical
  have hWidth : 0 ≤ b - a := sub_nonneg.mpr (hx.1.trans hx.2)
  have hFact : 0 < (S.card.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  by_cases hxS : x ∈ S
  · rw [hZero x hxS, abs_zero]
    positivity
  let P : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hP (z : ℝ) : P.eval z = ∏ r ∈ S, (z - r) := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hPx : P.eval x ≠ 0 := by
    rw [hP]
    exact Finset.prod_ne_zero_iff.mpr (fun r hr => sub_ne_zero.mpr (fun h => hxS (h ▸ hr)))
  let c := g 0 x / P.eval x
  let G (k : ℕ) (t : ℝ) := g k t - c * ((Polynomial.derivative^[k]) P).eval t
  have hDG : ∀ k < S.card, ∀ t ∈ Icc a b, HasDerivAt (G k) (G (k + 1) t) t := by
    intro k hk t ht
    have h := (hD k hk t ht).sub ((((Polynomial.derivative^[k]) P).hasDerivAt t).const_mul c)
    simpa only [G, Function.iterate_succ_apply'] using h
  have hxG : G 0 x = 0 := by
    simp only [G, Function.iterate_zero_apply, c, div_mul_cancel₀ _ hPx, sub_self]
  have hSG (z : ℝ) (hz : z ∈ S) : G 0 z = 0 := by
    have hp : P.eval z = 0 := by rw [hP]; exact Finset.prod_eq_zero hz (sub_self z)
    simp only [G, Function.iterate_zero_apply, hp, mul_zero, sub_zero, hZero z hz]
  let T := insert x S
  have hT : T.card = S.card + 1 := Finset.card_insert_of_notMem hxS
  have hTI (r : ℝ) (hr : r ∈ T) : r ∈ Icc a b := by
    rcases Finset.mem_insert.mp hr with h | h
    · exact h ▸ hx
    · exact hS r h
  have hTZ (r : ℝ) (hr : r ∈ T) : G 0 r = 0 := by
    rcases Finset.mem_insert.mp hr with h | h
    · exact h ▸ hxG
    · exact hSG r h
  let z := T.orderEmbOfFin hT
  have hzT (i : Fin (S.card + 1)) : z i ∈ T := T.orderEmbOfFin_mem hT i
  obtain ⟨w, _, hWI, hWZero⟩ := exists_ordered_local_derivative_ladder_zeros G hDG z.strictMono
    (fun i => hTI _ (hzT i)) (fun i => hTZ _ (hzT i)) (Nat.le_succ S.card)
  let t := w ⟨0, by omega⟩
  have htI : t ∈ Icc a b := hWI _
  have htZ : G S.card t = 0 := hWZero _
  have hDerivative : (Polynomial.derivative^[S.card]) P = (S.card.factorial : ℝ[X]) := by
    unfold P
    rw [Polynomial.iterate_derivative_prod_X_sub_C (le_refl S.card)]
    simp
  have hcD : g S.card t = c * (S.card.factorial : ℝ) := by
    change g S.card t - c * ((Polynomial.derivative^[S.card]) P).eval t = 0 at htZ
    rw [hDerivative, Polynomial.eval_natCast, sub_eq_zero] at htZ
    exact htZ
  have hc : |c| ≤ B / (S.card.factorial : ℝ) := by
    apply (le_div_iff₀ hFact).mpr
    have h := hBound t htI
    rwa [hcD, abs_mul, abs_of_pos hFact] at h
  have hProd : |P.eval x| ≤ (b - a) ^ S.card := by
    rw [hP, Finset.abs_prod]
    refine (Finset.prod_le_prod (s := S) (f := fun r : ℝ => |x - r|) (g := fun _ => b - a)
      (fun _ _ => abs_nonneg _) ?_).trans_eq ?_
    · intro r hr
      have h := hS r hr
      exact abs_le.mpr ⟨by linarith only [hx.1, h.2], by linarith only [hx.2, h.1]⟩
    · simp
  have hcx : g 0 x = c * P.eval x := (div_mul_cancel₀ _ hPx).symm
  rw [hcx, abs_mul]
  exact (mul_le_mul hc hProd (abs_nonneg _) (div_nonneg hB hFact.le)).trans_eq (by ring)

end KacFiniteMomentLimitSet
