import KacChapterSeven.SegmentComparison
import KacLimitSet2611.KacAffineSqrtPrefixC1

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def signedPrefix (m b : Path) (k : ℕ) (s : Bool) (w : MarkTable) :=
  fun j => gapSign s ^ j * gapVar m b k (w j)

def signedFull (m b : Path) (k : ℕ) (s : Bool) (w : MarkTable) :=
  fun j => gapSign s ^ j * byDegree b w j / sd m b (k+1)

def segmentError (L H : ℝ) (P n k : ℕ) (u : ℝ) :=
  14 * segmentCost L H P n k * Real.exp (-u) + 280 * gapSlope P n

theorem segmentCost_nonneg (L H : ℝ) (P n k : ℕ) : 0 ≤ segmentCost L H P n k := by
  have := horizon_pos n
  have ht := Real.log_natCast_nonneg n
  have he := third_nonneg (gaussianReal 0 1)
  have hg := gapHeight_pos L k
  unfold segmentCost earlyCap leftWeight rowExponent gapOffset gapBudget
  positivity

theorem segment_jet {m b : Path} {L H : ℝ} {P n k d : ℕ} {z : GapWorld}
    (hL : 30 ≤ L) (hH : 0 < H) (hk : k < n) (hl : liveGap L H n k)
    (hc : cleanSplice m b L H P n z) (s : Bool)
    (hd : d+1 = rightCut L H n k) {u : ℝ} (hu : 0 ≤ u) :
    JetClose (kacSechEval (signedPrefix m b k s (gapSplice L H n z)) d)
      (kacSechEval (rawGap (k,s) z) d) u (segmentError L H P n k u) := by
  have he : 0 ≤ gapSlope P n := by have := horizon_pos n; unfold gapSlope; positivity
  exact kacSechEval_value_and_deriv_sub_le_of_affine_sqrt_prefix hu
    (segmentCost_nonneg _ _ _ _ _) he (fun _ ht =>
      gap_splice_prefix hL hH hk hl hc s (ht.trans_eq hd))

theorem signedFull_bound {m b : Path} (hm : ∀ i, 2 ≤ m i) {n : ℕ} {w : MarkTable}
    (hw : ∀ j ≤ n, |byDegree b w j| ≤ (n:ℝ)^10) (k : ℕ) (s : Bool) (j : ℕ) :
    |finitePath n (signedFull m b k s w) j| ≤ (n:ℝ)^10*((j:ℝ)+1) := by
  unfold finitePath
  split_ifs with hj
  · have hs := sd_large hm b (k+1)
    rw [signedFull,abs_div,abs_of_pos (zero_lt_one.trans_le hs),abs_mul,abs_pow,gapSign_abs,
      one_pow,one_mul]
    exact (div_le_self (abs_nonneg _) hs).trans ((hw j hj).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))))
  rw [abs_zero]
  positivity

theorem differential_shift {X Y U V : ℝ → ℝ} {u r t : ℝ}
    (hx : DifferentiableAt ℝ X u) (hy : DifferentiableAt ℝ Y u)
    (hv : DifferentiableAt ℝ V u) (hh : JetClose X Y u r) (he : JetClose V U u t) :
    JetClose (X + (V-Y)) U u (r+t) := by
  unfold JetClose
  rw [Pi.add_apply,Pi.sub_apply,deriv_add hx (hv.sub hy),deriv_sub hv hy,
    show X u + (V u - Y u) - U u = (X u-Y u)+(V u-U u) by ring,
    show deriv X u + (deriv V u - deriv Y u) - deriv U u =
      (deriv X u - deriv Y u)+(deriv V u - deriv U u) by ring]
  exact ⟨(abs_add_le _ _).trans (add_le_add hh.1 he.1),
    (abs_add_le _ _).trans (add_le_add hh.2 he.2)⟩

end KacChapterSeven
