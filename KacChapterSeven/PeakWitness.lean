import KacChapterSeven.PeakSelection

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def PeakWitness (S V : Finset ℝ) (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X])
    (s H δ : ℝ) (p : ℕ) :=
  V ⊆ peakSet S l L P s H ∧ V.card = p ∧ SpacedSet V δ

/-- Simultaneous selection on the finite grid of test centres in C.2.7.
The potential is the sum of the log ratios of marked and polynomial maxima. -/
theorem PeakMesh.witnesses {S C : Finset ℝ} {l : ℝ → ℝ} {r : ℕ} {L Q Y a b H δ : ℝ}
    {P : ℝ[X]} (h : PeakMesh S l r L Q Y a b)
    (hc : ∀ t ∈ C, t ∈ Icc (1/3) Q) (hne : P ≠ 0) {J p k : ℕ}
    (hd : P.natDegree+J*(p*k) ≤ r) (hcost : C.card*((↑(p*k):ℝ)*peakPenalty r Y) ≤ H/2)
    (hsteps : C.card*(L*b-(L*a-1)) < J*(H/2)) (hpack : LocalPacking S δ k) (hδ : 0 ≤ δ) :
    ∃ U ⊆ S, U.card ≤ J*(p*k) ∧ ∀ t ∈ C, ∃ V,
      PeakWitness S V l L (P*filterPoly U id) t H δ p := by
  obtain ⟨U,hu,hu',hs⟩ := h.select hc hne hd hcost hsteps
  refine ⟨U,hu,hu',?_⟩
  intro t ht
  exact hpack.extract hδ (Finset.filter_subset _ _) (hs _ ht)

theorem PeakWitness.mem {S V : Finset ℝ} {l : ℝ → ℝ} {L s H δ : ℝ}
    {P : ℝ[X]} {p : ℕ} (h : PeakWitness S V l L P s H δ p) :
    V ⊆ S := h.1.trans (Finset.filter_subset _ _)

def isolatePoly (P : ℝ[X]) (V : Finset ℝ) (x : ℝ) :=
  P*filterPoly (V.erase x) id

theorem isolatePoly_zero {P : ℝ[X]} {V : Finset ℝ} {x y : ℝ}
    (hy : y ∈ V) (hne : y ≠ x) : (isolatePoly P V x).eval y = 0 := by
  rw [isolatePoly,eval_mul,filterPoly_zero (Finset.mem_erase.mpr ⟨hne,hy⟩),mul_zero]

theorem isolated_bound {V : Finset ℝ} {Y δ x : ℝ} (hy : 0 ≤ Y)
    (hv : ∀ y ∈ V, y ∈ Icc 0 (2*Y)) (h : SpacedSet V δ) (hx : x ∈ V) (hδ : 0 ≤ δ) :
    (δ/(1+2*Y))^(V.erase x).card ≤ |(filterPoly (V.erase x) id).eval x| := by
  rw [eval_filterPoly,groupWeight,Finset.abs_prod]
  refine le_trans (by simp only [Finset.prod_const,le_refl] : _ ≤ ∏ _ ∈ V.erase x, (δ/(1+2*Y))) ?_
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro y hye
  obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hye
  have hpos : 0 < 1+y := by linarith [(hv _ hy').1]
  rw [lossFactor,id_eq,abs_div,abs_of_pos hpos]
  exact div_le_div₀ (abs_nonneg _) (h _ hx _ hy' hne.symm).le hpos
    (by linarith [(hv _ hy').2])

end KacChapterSeven
