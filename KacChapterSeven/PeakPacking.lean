import KacChapterSeven.PeakLoss

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def peakSet (S : Finset ℝ) (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X]) (s H : ℝ) :=
  S.filter fun x => Real.exp (peakLog S l L P s - H) ≤ peakTerm l L P s x

def LocalPacking (S : Finset ℝ) (δ : ℝ) (k : ℕ) : Prop :=
  ∀ x ∈ S, (S.filter fun y => |y-x| ≤ δ).card ≤ k

def SpacedSet (U : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ < |x-y|

theorem LocalPacking.extract {S : Finset ℝ} {δ : ℝ} {k : ℕ} (h : LocalPacking S δ k)
    (hδ : 0 ≤ δ) {U : Finset ℝ} (hu : U ⊆ S) {p : ℕ} (hp : p*k < U.card) :
    ∃ V ⊆ U, V.card = p ∧ SpacedSet V δ := by
  induction p generalizing U with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp [SpacedSet]⟩
  | succ p ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hp)
    let T := S.filter fun y => |y-x| ≤ δ
    have ht : T.card ≤ k := h x (hu hx)
    have hh : p*k < (U \ T).card := by
      rw [Nat.succ_mul] at hp
      have := Finset.le_card_sdiff T U
      omega
    obtain ⟨V,hv,he,hs⟩ := ih (Finset.sdiff_subset.trans hu) hh
    have hz (y) (hy : y ∈ V) : δ < |y-x| := by
      have hn := Finset.mem_sdiff.mp (hv hy)
      exact lt_of_not_ge (fun ht' => hn.2 (Finset.mem_filter.mpr ⟨hu hn.1,ht'⟩))
    have hne : x ∉ V := fun hm => by simpa using hδ.trans_lt (hz _ hm)
    refine ⟨insert x V,Finset.insert_subset hx (hv.trans Finset.sdiff_subset),
      by rw [Finset.card_insert_of_notMem hne,he],?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hb with rfl|hb'
    · exact (hab rfl).elim
    · rw [abs_sub_comm]; exact hz _ hb'
    · exact hz _ ha'
    exact hs _ ha' _ hb' hab

theorem peakSet_disjoint {S V : Finset ℝ} {l : ℝ → ℝ} {L s H : ℝ} {P : ℝ[X]} :
    Disjoint V (peakSet S l L (P*filterPoly V id) s H) := by
  apply Finset.disjoint_left.mpr
  intro x hx hh
  have h := (Finset.mem_filter.mp hh).2
  simp only [peakTerm,polyEnvelope,eval_mul,filterPoly_zero hx,mul_zero,abs_zero,zero_mul] at h
  exact (Real.exp_pos _).not_ge h

end KacChapterSeven
