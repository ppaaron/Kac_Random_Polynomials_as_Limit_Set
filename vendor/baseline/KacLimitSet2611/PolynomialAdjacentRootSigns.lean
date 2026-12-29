import KacLimitSet2611.KacAtomlessSimpleRoots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! At consecutive simple real roots, the derivatives have opposite
signs. Divide out both factors and use continuity of the quotient. -/
open Polynomial Set

namespace KacLimitSet2611

theorem separablePolynomial_derivative_eval_ne_zero {p : ℝ[X]} (h : p.Separable)
    {x : ℝ} (hx : p.IsRoot x) : p.derivative.eval x≠0 := by
  intro hz
  obtain ⟨u,v,huv⟩ := h
  have hEval := congrArg (eval x) huv
  simp [eval_add,eval_mul,show p.eval x=0 from hx,hz] at hEval

private theorem polynomial_eval_mul_pos_of_nonzero_on_Icc
    (q : ℝ[X]) {a b : ℝ} (hab : a<b) (hq : ∀ x∈Icc a b, q.eval x≠0) :
    0<q.eval a*q.eval b := by
  have h₁ := hq a ⟨le_rfl,hab.le⟩
  have h₂ := hq b ⟨hab.le,le_rfl⟩
  rcases lt_or_gt_of_ne h₁ with ha | ha <;> rcases lt_or_gt_of_ne h₂ with hb | hb
  · exact mul_pos_of_neg_of_neg ha hb
  · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hab.le q.continuous.continuousOn ⟨ha.le,hb.le⟩
    exact False.elim (hq x hx hz)
  · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hab.le q.continuous.continuousOn ⟨hb.le,ha.le⟩
    exact False.elim (hq x hx hz)
  · exact mul_pos ha hb

theorem derivative_eval_mul_neg_of_adjacent_roots {p : ℝ[X]} (hp : p.Separable)
    {a b : ℝ} (hab : a<b) (ha : p.IsRoot a) (hb : p.IsRoot b)
    (hinside : ∀ x∈Ioo a b, ¬p.IsRoot x) :
    p.derivative.eval a*p.derivative.eval b<0 := by
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr ha
  have hbg : g.IsRoot b := by
    have he : p.eval b=0 := hb
    rw [hg,eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab.ne')
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hbg
  have hpq : p=(X-C a)*((X-C b)*q) := by rw [hg,hq]
  have hda : p.derivative.eval a=(a-b)*q.eval a := by
    rw [hpq]
    simp [derivative_mul,eval_mul,eval_sub]
  have hdb : p.derivative.eval b=(b-a)*q.eval b := by
    rw [hpq]
    simp [derivative_mul,eval_mul,eval_sub]
  have hne (x : ℝ) (hx : x∈Icc a b) : q.eval x≠0 := by
    intro hz
    rcases (lt_or_eq_of_le hx.1) with h₁ | h₁
    · rcases (lt_or_eq_of_le hx.2) with h₂ | h₂
      · apply hinside x ⟨h₁,h₂⟩
        change p.eval x=0
        rw [hpq]
        simp [eval_mul,hz]
      · subst x
        exact separablePolynomial_derivative_eval_ne_zero hp hb (by rw [hdb,hz,mul_zero])
    · subst x
      exact separablePolynomial_derivative_eval_ne_zero hp ha (by rw [hda,hz,mul_zero])
  rw [hda,hdb,show (a-b)*q.eval a*((b-a)*q.eval b) =
    ((a-b)*(b-a))*(q.eval a*q.eval b) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hab) (sub_pos.mpr hab))
    (polynomial_eval_mul_pos_of_nonzero_on_Icc q hab hne)

end KacLimitSet2611
