import Mathlib

/-! A decreasing ladder of ordered real zeros under differentiation. -/
open Set

namespace KacLimitSet2611

theorem exists_ordered_derivative_zeros {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hD : ∀ x, HasDerivAt f (g x) x) {z : Fin (n+1) → ℝ} (hz : StrictMono z)
    (hI : ∀ i,z i∈Icc a b) (hzero : ∀ i,f (z i)=0) :
    ∃ w : Fin n → ℝ, StrictMono w ∧ (∀ i,w i∈Icc a b) ∧ (∀ i,g (w i)=0) := by
  have hZ (i : Fin n) : z i.castSucc < z i.succ := hz (by exact Nat.lt_succ_self i.val)
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hW (i : Fin n) : ∃ w ∈ Ioo (z i.castSucc) (z i.succ),g w=0 :=
    exists_hasDerivAt_eq_zero (hZ i) hcont.continuousOn
      ((hzero _).trans (hzero _).symm) (fun x _ => hD x)
  choose w hw hg using hW
  refine ⟨w,?_,?_,hg⟩
  · intro i j hij
    have hh : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact (hw i).2.trans_le ((hz.monotone hh).trans (hw j).1.le)
  · intro i
    exact ⟨(hI i.castSucc).1.trans (hw i).1.le,(hw i).2.le.trans (hI i.succ).2⟩

theorem exists_ordered_derivative_ladder_zeros (g : ℕ → ℝ → ℝ)
    (hD : ∀ k x, HasDerivAt (g k) (g (k+1) x) x)
    {h : ℕ} {a b : ℝ} {z : Fin h → ℝ} (hz : StrictMono z)
    (hI : ∀ i,z i∈Icc a b) (hzero : ∀ i,g 0 (z i)=0)
    {q : ℕ} (hq : q≤h) :
    ∃ w : Fin (h-q) → ℝ, StrictMono w ∧ (∀ i,w i∈Icc a b) ∧ (∀ i,g q (w i)=0) := by
  induction q with
  | zero => simpa only [Nat.sub_zero] using Exists.intro z (And.intro hz (And.intro hI hzero))
  | succ q ih =>
      obtain ⟨w,hw,hwi,hwz⟩ := ih (q.le_succ.trans hq)
      have hEq : h-q=(h-(q+1))+1 := by omega
      let u (i : Fin ((h-(q+1))+1)) := w (Fin.cast hEq.symm i)
      have hu : StrictMono u := fun _ _ hij => hw (by exact hij)
      exact exists_ordered_derivative_zeros (hD q) hu 
        (fun i => hwi (Fin.cast _ i)) (fun i => hwz (Fin.cast _ i))

end KacLimitSet2611

