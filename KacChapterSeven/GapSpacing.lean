import KacChapterSeven.AdvanceBound
import KacChapterSeven.GapPrefix

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem packed_times {f : ℕ → ℝ} {H a b : ℝ} {s : Finset ℕ} (hab : a ≤ b)
    (ha : ∀ i ∈ s, a + H ≤ f i) (hb : ∀ i ∈ s, f i ≤ b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + H ≤ f j) :
    s.card * H ≤ b-a := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simpa using sub_nonneg.mpr hab
  | insert j s hj ih =>
    have hj' : j ∈ insert j s := Finset.mem_insert_self _ _
    have h (i : ℕ) (hi : i ∈ s) : i ∈ insert j s := Finset.mem_insert_of_mem hi
    have h₁ := ih (show a ≤ f j-H by linarith only [ha _ hj'])
      (fun i hi => ha _ (h i hi)) (fun i hi => le_sub_iff_add_le.mpr
        (hsep _ (h i hi) _ hj' (hj i hi)))
      (fun i hi k hk => hsep _ (h i hi) _ (h k hk))
    rw [Finset.card_insert_of_notMem (fun hj' => lt_irrefl j (hj _ hj'))]
    push_cast
    linarith only [h₁,hb _ hj']

def clipRight (L : ℝ) (n k : ℕ) := min (clusterTime L (k+1)) (Real.log n)

def liveGap (L H : ℝ) (n k : ℕ) := gapStart L k+2*H ≤ clipRight L n k

def affectsGap (L H : ℝ) (n : ℕ) (m : ℕ → ℝ) (p : ℕ × ℕ) (k : ℕ) : Prop :=
  clusterTime L (k+1) ≤ Real.log (m p.1) ∧
  Real.log ((p.2:ℝ)+1)+H/2 ≤ clipRight L n k

theorem clipRight_spacing {L H : ℝ} {n i j : ℕ} (hL : 30 ≤ L)
    (hij : i < j) (hj : liveGap L H n j) :
    clipRight L n i + 2*H ≤ clipRight L n j := by
  have ht : StrictMono (clusterTime L) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [cluster_time_next]
    have := width_pos k
    exact lt_add_of_pos_right _ (mul_pos (by linarith) this)
  apply le_trans _ hj
  apply add_le_add_left
  exact (min_le_left _ _).trans ((ht.monotone hij).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (width_pos _).le)))

theorem affect_distance {L H : ℝ} {n k : ℕ} {m : ℕ → ℝ} {p : ℕ × ℕ}
    (h : affectsGap L H n m p k) : H/2 ≤ leadDistance m p.1 p.2 :=
  le_sub_iff_add_le'.mpr (h.2.trans ((min_le_left _ _).trans h.1))

theorem affect_count {L H : ℝ} {m : ℕ → ℝ} {n : ℕ} {p : ℕ × ℕ}
    (hL : 30 ≤ L) (hH : 0 ≤ H) (hd : 0 ≤ leadDistance m p.1 p.2)
    (s : Finset ℕ) (hg : ∀ i ∈ s, liveGap L H n i ∧ affectsGap L H n m p i) :
    s.card * (H/2) ≤ leadDistance m p.1 p.2 := by
  apply packed_times (f:=clipRight L n) (sub_nonneg.mp hd) (fun i hi => (hg i hi).2.2)
    (fun i hi => (min_le_left _ _).trans (hg i hi).2.1)
  intro i _ j hj hij
  linarith only [hH,clipRight_spacing hL hij (hg j hj).1]

end KacChapterSeven
