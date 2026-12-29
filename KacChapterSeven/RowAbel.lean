import KacChapterSeven.DampingScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def rowTerm (m b : Path) (σ : ℝ) (w : MarkTable) (i : ℕ) :=
  σ^i*localVariable m b i w

def rowFactor (L A : ℝ) (n : ℕ) :=
  (4*(rowExponent A n+1)+40)*Real.exp (L+1)

theorem localAllowance_eq (m b : Path) (L A : ℝ) (n J : ℕ) :
    localAllowance L A n m b J = rowFactor L A n * (scaleSD m b J * √(J:ℝ)) := by
  unfold localAllowance rowFactor
  ring

theorem rowFactor_pos {n : ℕ} (hn : 3 ≤ n) (L : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    0 < rowFactor L A n := by
  have ht := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  unfold rowFactor rowExponent
  positivity

theorem local_bound {m b : Path} {L A σ : ℝ} {w : MarkTable} {n J u : ℕ}
    (hw : w ∉ localFailure L A n m b) (hσ : |σ| = 1)
    (_hj : J-1 ≤ u) (hu : u < 2*J) (hn : u ≤ n+1)
    (ha : 0 ≤ localAllowance L A n m b J) :
    |∑ i ∈ Finset.Ico (J-1) u, rowTerm m b σ w i| ≤ localAllowance L A n m b J := by
  by_cases h : J ≤ u
  · exact (not_le.mp (fun h' => hw ⟨J,h.trans hn,u,hn,σ,hσ,h,hu,h'⟩)).le
  rw [Finset.Ico_eq_empty_of_le (by omega),Finset.sum_empty,abs_zero]
  exact ha

theorem local_subinterval {m b : Path} {L A σ : ℝ} {w : MarkTable} {n J a u : ℕ}
    (hw : w ∉ localFailure L A n m b) (hσ : |σ| = 1)
    (hj : J-1 ≤ a) (ha : a ≤ u) (hu : u < 2*J) (hn : u ≤ n+1)
    (h : 0 ≤ localAllowance L A n m b J) :
    |∑ i ∈ Finset.Ico a u, rowTerm m b σ w i| ≤ 2*localAllowance L A n m b J := by
  have he := Finset.sum_Ico_consecutive (rowTerm m b σ w) hj ha
  rw [eq_sub_of_add_eq' he,two_mul]
  exact (abs_sub _ _).trans (add_le_add (local_bound hw hσ (hj.trans ha) hu hn h)
    (local_bound hw hσ hj (ha.trans_lt hu) (ha.trans hn) h))

end KacChapterSeven
