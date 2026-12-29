import KacLimitSet2611.PolynomialAdjacentRootSigns
import Mathlib.Data.List.Chain

/-! Counting either sign of the derivative at the ordered simple real
roots gives half the distinct-root count with an error at most 1/2. -/
open Polynomial Set

namespace KacLimitSet2611

private theorem countP_half_of_alternating {α : Type*} (q : α → Bool) :
    ∀ l : List α, l.IsChain (fun x y => q x≠q y) →
      |2*(l.countP q:ℤ)-(l.length:ℤ)|≤1 := by
  intro l
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    intro _
    cases h : q a <;> norm_num [List.countP_cons,h]
  | cons_cons a b l ih₁ _ =>
    intro hl
    have hflip := (List.isChain_cons_cons.mp hl).1
    have ht : l.IsChain (fun x y => q x≠q y) := by simpa using hl.drop 2
    have h := ih₁ ht
    cases ha : q a <;> cases hb : q b <;>
      simp [ha,hb] at hflip
    all_goals
      first
      | contradiction
      | simp [ha,hb]
        convert h using 2
        ring

noncomputable def polynomialCriticalSignCount (p : ℝ[X]) (rising : Bool) : ℕ :=
  (p.roots.toFinset.filter (fun x => decide (0<p.derivative.eval x)=rising)).card

theorem polynomialCriticalSignCount_half_error {p : ℝ[X]} (hp : p.Separable)
    (rising : Bool) :
    |(polynomialCriticalSignCount p rising:ℝ)-(realRootCount p univ:ℝ)/2|≤1/2 := by
  classical
  let S := p.roots.toFinset
  let l := S.sort
  let q (x : ℝ) := decide (decide (0<p.derivative.eval x)=rising)
  have hord : l.SortedLT := S.sortedLT_sort
  have hroot (x : ℝ) (hx : x∈l) : p.IsRoot x :=
    (mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp ((Finset.mem_sort _).mp hx))
  have hchain : l.IsChain (fun x y => q x≠q y) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i<l.length := by omega
    let a := l[i]
    let b := l[i+1]
    have hab : a<b := (hord.getElem_lt_getElem_iff (hi:=hi') (hj:=hi)).mpr (Nat.lt_succ_self _)
    have ha := hroot a (List.getElem_mem hi')
    have hb := hroot b (List.getElem_mem hi)
    have hNo : ∀ x ∈ Ioo a b, ¬ p.IsRoot x := by
      intro x hx hxp
      have hmem : x∈l := (Finset.mem_sort _).mpr (Multiset.mem_toFinset.mpr
        ((mem_roots hp.ne_zero).mpr hxp))
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hmem
      have h₁ : i<j.val := (hord.getElem_lt_getElem_iff (hi:=hi') (hj:=j.isLt)).mp
        (by simpa only [a,List.get_eq_getElem,←hj] using hx.1)
      have h₂ : j.val < i+1 := (hord.getElem_lt_getElem_iff (hi:=j.isLt) (hj:=hi)).mp
        (by simpa only [b,List.get_eq_getElem,←hj] using hx.2)
      omega
    have hn := derivative_eval_mul_neg_of_adjacent_roots hp hab ha hb hNo
    change q a≠q b
    rcases mul_neg_iff.mp hn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · cases rising <;> simp [q,h₁,h₂.le,not_le.mpr h₁,not_lt_of_ge h₂.le]
    · cases rising <;> simp [q,h₂,h₁.le,not_le.mpr h₂,not_lt_of_ge h₁.le]
  have hcard : l.countP q=polynomialCriticalSignCount p rising := by
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((S.sort_nodup _).filter _),
      List.toFinset_filter,Finset.sort_toFinset]
    simp only [q,decide_eq_true_eq,polynomialCriticalSignCount,S]
  have hlen : l.length=realRootCount p univ := by
    rw [realRootCount_univ]
    exact Finset.length_sort _
  have h := countP_half_of_alternating q l hchain
  rw [hcard,hlen,abs_le] at h
  rw [abs_le]
  have hlo : -(1:ℝ)≤2*(polynomialCriticalSignCount p rising:ℝ)-(realRootCount p univ:ℝ) := by
    exact_mod_cast h.1
  have hhi : 2*(polynomialCriticalSignCount p rising:ℝ)-(realRootCount p univ:ℝ)≤1 := by
    exact_mod_cast h.2
  constructor <;> linarith only [hlo,hhi]

end KacLimitSet2611
