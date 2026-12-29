import KacChapterSeven.FlipGrid
import KacChapterSeven.WitnessRoots

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def flipScore (P : Polynomial ℝ) (y : Path) (J : ℕ) :=
  ∑ i ∈ Finset.range J, if P.eval (y i)*P.eval (y (i+1)) < 0 then (1:ℝ) else 0

def sideScore (y : Path) (J : ℕ) (σ : ℝ) (n : ℕ) (X : Path) :=
  flipScore (kacPolynomial (signedKacCoefficients σ X) n) y J

def score (y : Path) (J n : ℕ) (X : Path) :=
  sideScore y J 1 n X + sideScore y J (-1) n X

def totalScore (y : Path) (J n : ℕ) (X : Path) :=
  score y J n X + score y J n (reverseKacCoefficients n X)

theorem score_range (y : Path) (J n : ℕ) (X : Path) :
    0 ≤ totalScore y J n X ∧ totalScore y J n X ≤ 4*J := by
  have h (P : Polynomial ℝ) : 0 ≤ flipScore P y J ∧ flipScore P y J ≤ J := by
    unfold flipScore
    constructor
    · exact Finset.sum_nonneg (fun i _ => by split <;> norm_num)
    · apply le_trans _ (show (∑ _i ∈ Finset.range J, (1:ℝ)) ≤ J by simp)
      exact Finset.sum_le_sum (fun i _ => by split <;> norm_num)
  unfold totalScore score sideScore
  constructor
  · exact add_nonneg (add_nonneg (h _).1 (h _).1) (add_nonneg (h _).1 (h _).1)
  · apply (add_le_add (add_le_add (h _).2 (h _).2) (add_le_add (h _).2 (h _).2)).trans
    linarith

theorem flip_count {y : Path} (hy : StrictMono y) {b : ℝ} (hb : b ≤ y 0)
    {a : ℝ} (hab : a ≤ b) (J : ℕ) (P : Polynomial ℝ) :
    (realRootCount P (Icc a b) : ℝ) + flipScore P y J ≤
      (realRootCount P (Icc a (y J)) : ℝ) := by
  let A (i : ℕ) := Ioo (y i) (y (i+1))
  have hd : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hx'
    rcases lt_or_gt_of_ne hij with h|h
    · exact not_lt_of_ge (hy.monotone (Nat.succ_le_of_lt h)) (hx'.1.trans hx.2)
    · exact not_lt_of_ge (hy.monotone (Nat.succ_le_of_lt h)) (hx.1.trans hx'.2)
  have hsub (i : ℕ) (hi : i ∈ Finset.range J) : A i ⊆ Ioo b (y J) :=
    Ioo_subset_Ioo (hb.trans (hy.monotone (Nat.zero_le i)))
      (hy.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  have hs := count_many_lower (P:=P) hsub hd
  have hc := count_disjoint_lower (P:=P)
    (Icc_subset_Icc (le_refl a) (hb.trans (hy.monotone (Nat.zero_le J))))
    (B:=Ioo b (y J)) (fun _ ht => ⟨hab.trans ht.1.le,ht.2.le⟩)
    (disjoint_left.mpr (fun _ hx hx' => (not_lt_of_ge hx.2) hx'.1))
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((Nat.add_le_add_left hs _).trans hc)
  push_cast at h
  apply le_trans _ h
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i hi
  split
  · rename_i h
    exact_mod_cast (flip_has_root (hy (Nat.lt_succ_self i)) h)
  · exact Nat.cast_nonneg _

end KacChapterSeven
