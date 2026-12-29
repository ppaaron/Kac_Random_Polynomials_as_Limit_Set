import KacChapterSeven.PeakCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

variable {S U : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b s : ℝ} {P : ℝ[X]}

theorem PeakMesh.degree (h : PeakMesh S l r L Q Y a b) (hp : P.natDegree+U.card ≤ r)
    (hne : P ≠ 0) (hu : U ⊆ S) :
    (P*filterPoly U id).natDegree ≤ r ∧ P*filterPoly U id ≠ 0 :=
  ⟨natDegree_mul_le.trans ((Nat.add_le_add_left (filterPoly_degree _ _) _).trans hp),
    mul_ne_zero hne (filterPoly_ne (fun _ hi => (h.bounds _ (hu hi)).1.1))⟩

theorem PeakMesh.cost (h : PeakMesh S l r L Q Y a b) (hp : P.natDegree+U.card ≤ r)
    (hne : P ≠ 0) (hs : s ∈ Icc (1/3) Q) (hu : U ⊆ S) :
    Real.log (weightedMax P L s) - U.card*peakCost r Y ≤
      Real.log (weightedMax (P*filterPoly U id) L s) := by
  induction U using Finset.induction_on with
  | empty => simp [filterPoly]
  | @insert i U hi ih =>
    have hu' : U ⊆ S := (Finset.subset_insert _ _).trans hu
    have ht : i ∈ S := hu (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hi] at hp
    have hp' : P.natDegree+U.card ≤ r := by omega
    obtain ⟨_,hpn⟩ := h.degree hp' hne hu'
    have hd : (P*filterPoly U id).natDegree + 1 ≤ r := by
      have hh := natDegree_mul_le (p:=P) (q:=filterPoly U id)
      have := filterPoly_degree U id
      omega
    have ha := h.cost_one hd hpn hs ht
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      show insert i U = U ∪ {i} by ext; simp,
      filterPoly_union id (Finset.disjoint_singleton_right.mpr hi),←mul_assoc]
    linarith only [ih hp' hu',ha]

theorem PeakMesh.term_growth (h : PeakMesh S l r L Q Y a b) (hu : U ⊆ S)
    {x : ℝ} (hx : x ∈ S) :
    peakTerm l L (P*filterPoly U id) s x ≤
      peakTerm l L P s x * Real.exp (U.card*Real.log (1+2*Y)) := by
  have hy := h.width
  rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  have ha := (filterPoly_bound (S:=U) (p:=id) (fun i hi =>
    (h.bounds _ (hu hi)).1.1) (h.bounds _ hx).1.1).trans
    (pow_le_pow_left₀ (by linarith [(h.bounds _ hx).1.1])
      (add_le_add_right (h.bounds _ hx).1.2 1) _)
  unfold peakTerm polyEnvelope
  rw [eval_mul,abs_mul]
  exact le_trans (by ring_nf; exact le_rfl : _ ≤
    Real.exp (L*l x) * (|P.eval x| * Real.exp (-(L*s*x))) * |(filterPoly U id).eval x|)
      (mul_le_mul_of_nonneg_left ha (by positivity))

end KacChapterSeven
