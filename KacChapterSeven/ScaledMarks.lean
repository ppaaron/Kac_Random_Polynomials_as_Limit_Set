import KacChapterSeven.GridRoots

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def scaledMarks (w m a : ℝ) (Y : Path) (v : Path × Path) : Path :=
  fun i => restored w m Y v i / a

def reverseMarks (n : ℕ) : Path × Path → Path × Path :=
  Prod.map (reverseCoefficientPrefix n) (reverseCoefficientPrefix n)

theorem reverseMarks_preserving (n : ℕ) :
    MeasurePreserving (reverseMarks n) restorations restorations :=
  (measurePreserving_reverseCoefficientPrefix markExp n).prod
    (measurePreserving_reverseCoefficientPrefix markCoin n)

theorem reverseMarks_apply {i n : ℕ} (hi : i ≤ n) (w m a : ℝ) (Y : Path) (v : Path × Path) :
    reverseKacCoefficients n (scaledMarks w m a Y v) i =
      scaledMarks w m a (reverseKacCoefficients n Y) (reverseMarks n v) i := by
  have he (x : Path) : reverseCoefficientPrefix n x i = x (n-i) := by
    change x (if i ≤ n then n-i else i) = _
    rw [if_pos hi]
  simp only [scaledMarks,reverseKacCoefficients,reverseMarks,Prod.map,restored,he]

theorem scaledMarks_roots {n : ℕ} {w m a : ℝ} {Y : Path} {v : Path × Path}
    (ha : 0 < a) (hy : ∃ i ≤ n, scaledMarks w m a Y v i ≠ 0) :
    realRootCount (kacPolynomial (scaledMarks w m a Y v) n) univ =
      realRootCount (kacPolynomial (restored w m Y v) n) univ := by
  have hx : ∃ i ≤ n, restored w m Y v i ≠ 0 := by
    obtain ⟨i,hi,hi'⟩ := hy
    exact ⟨i,hi,fun e => hi' (by rw [scaledMarks,e,zero_div])⟩
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero hy),
    realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero hx)]
  congr 1
  ext x
  have he : kacEval (scaledMarks w m a Y v) n x = kacEval (restored w m Y v) n x / a := by
    rw [kacEval,kacEval,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  simp [he,ha.ne']

theorem score_eval {w m a : ℝ} {n : ℕ} {Y Z : Path} {v : Path × Path}
    (he : ∀ i ≤ n, Z i = scaledMarks w m a Y v i) (σ p : ℝ) :
    (kacPolynomial (signedKacCoefficients σ Z) n).eval (markPoint p) =
      restoredEval w m Y n σ p v/a := by
  rw [kacPolynomial_eval,restoredEval,kacEval,kacEval,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [signedKacCoefficients,he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),scaledMarks,mul_pow]
  ring

theorem score_indicator {u σ w m a : ℝ} {K J n : ℕ} {Y Z : Path} {v : Path × Path}
    (ha : 0 < a) (he : ∀ i ≤ n, Z i = scaledMarks w m a Y v i) :
    sideScore (gridY u K) J σ n Z =
      ∑ i ∈ Finset.range J, (markFlips w m Y n σ (gridP u K i)).indicator
        (1 : Path × Path → ℝ) v := by
  unfold sideScore flipScore
  apply Finset.sum_congr rfl
  intro i _
  rw [gridY,gridY,grid_step,score_eval he,score_eval he,div_mul_div_comm]
  simp only [div_lt_iff₀ (mul_pos ha ha),zero_mul,indicator,markFlips,mem_setOf_eq,Pi.one_apply]

end KacChapterSeven
