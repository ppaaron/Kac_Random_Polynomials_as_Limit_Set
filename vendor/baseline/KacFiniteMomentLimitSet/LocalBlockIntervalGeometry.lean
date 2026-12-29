import KacFiniteMomentLimitSet.BlockIntervalExponential
import KacFiniteMomentLimitSet.PartialBlockErrorTail
import KacLimitSet2611.GrowingBlockIntervalCertificate

set_option autoImplicit false

/-! Convert whole-block deviations and stochastic endpoint-prefix bounds
into a local interval estimate. The endpoint cost is independent of the
number of coefficients in the block. -/

open Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem growingBlockPrefix_eq_interval {d : ℕ → ℕ} (hd : ∀ k, 0 < d k)
    (X : ∀ k, Fin (d k) → ℝ) (a : ℕ) :
    growingBlockPrefix hd X a = ∑ i ∈ Finset.Ico (growingBlockStart d (growingBlockCoordinate hd a).1) a,
      concatenateGrowingBlocks hd X i := by
  let p := growingBlockCoordinate hd a
  have hSpec : growingBlockStart d p.1 + p.2.val = a := growingBlockCoordinate_spec hd a
  change (∑ j ∈ range p.2.val, concatenateGrowingBlocks hd X (growingBlockStart d p.1 + j)) =
    ∑ i ∈ Finset.Ico (growingBlockStart d p.1) a, concatenateGrowingBlocks hd X i
  rw [← hSpec, Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _), Finset.sum_range_add]
  ring

theorem constant_block_variance_bound {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s)
    {a b : ℕ} (hab : a ≤ b) :
    (((growingBlockCoordinate (fun _ : ℕ => hd) b).1 - (growingBlockCoordinate (fun _ : ℕ => hd) a).1 : ℕ) : ℝ) *
        (d : ℝ) ^ (1 - s) ≤ (((b - a : ℕ) : ℝ) + (d : ℝ)) * (d : ℝ) ^ (-s) := by
  have h := sum_rpow_growingBlockLength_le (fun _ : ℕ => hd) (monotone_const : Monotone (fun _ : ℕ => d))
    (show 1 - s ≤ 1 by linarith) hab le_rfl 0
  simpa only [Nat.not_lt_zero, if_false, zero_add, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    show (1 - s) - 1 = -s by ring] using h

noncomputable def coefficientIntervalThreshold (A s B u : ℝ) (d a b : ℕ) : ℝ :=
  2 * Real.sqrt (A * (((b - a : ℕ) : ℝ) + d) * (d : ℝ) ^ (-s) * u) +
    64 * Real.sqrt (d : ℝ) * u + 2 * partialBlockThreshold B u d

theorem constant_block_prefix_bound_of_short_intervals {d N : ℕ} (hd : 0 < d)
    (X : ℕ → Fin d → ℝ) {M : ℝ}
    (hShort : ∀ a ≤ N, ∀ b ≤ N, b - a ≤ d →
      |∑ i ∈ Finset.Ico a b, concatenateGrowingBlocks (fun _ : ℕ => hd) X i| ≤ M)
    {x : ℕ} (hx : x ≤ N) : |growingBlockPrefix (fun _ : ℕ => hd) X x| ≤ M := by
  let p := growingBlockCoordinate (fun _ : ℕ => hd) x
  have hSpec : growingBlockStart (fun _ : ℕ => d) p.1 + p.2.val = x := growingBlockCoordinate_spec _ x
  have hStart : growingBlockStart (fun _ : ℕ => d) p.1 ≤ x := by omega
  have hLen : x - growingBlockStart (fun _ : ℕ => d) p.1 ≤ d := by
    have hVal : p.2.val < d := p.2.isLt
    omega
  rw [growingBlockPrefix_eq_interval]
  exact hShort _ (hStart.trans hx) x hx hLen

theorem local_interval_bound_from_block_and_prefix_bounds {d N : ℕ} (hd : 0 < d)
    (X : ℕ → Fin d → ℝ) {A s B u : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hBlocks : ∀ k ≤ N, ∀ l ≤ N,
      |∑ i ∈ Finset.Ico k l, ∑ j : Fin d, X i j| ≤ blockIntervalThreshold A s u d k l)
    (hShort : ∀ a ≤ N, ∀ b ≤ N, b - a ≤ d →
      |∑ i ∈ Finset.Ico a b, concatenateGrowingBlocks (fun _ : ℕ => hd) X i| ≤ partialBlockThreshold B u d)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    |∑ i ∈ Finset.Ico a b, concatenateGrowingBlocks (fun _ : ℕ => hd) X i| ≤
      coefficientIntervalThreshold A s B u d a b := by
  let k := (growingBlockCoordinate (fun _ : ℕ => hd) a).1
  let l := (growingBlockCoordinate (fun _ : ℕ => hd) b).1
  have hk : k ≤ N := (growingBlockCoordinate_le_self _ a).trans (hab.trans hb)
  have hl : l ≤ N := (growingBlockCoordinate_le_self _ b).trans hb
  have hDev := hBlocks k hk l hl
  have hPrefixA := constant_block_prefix_bound_of_short_intervals hd X hShort (hab.trans hb)
  have hPrefixB := constant_block_prefix_bound_of_short_intervals hd X hShort hb
  have hVar := constant_block_variance_bound hd hs hab
  have hRoot : Real.sqrt (((l - k : ℕ) : ℝ) * (A * (d : ℝ) ^ (1 - s)) * u) ≤
      Real.sqrt (A * (((b - a : ℕ) : ℝ) + d) * (d : ℝ) ^ (-s) * u) := by
    apply Real.sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVar hA) hu
    convert h using 1 <;> ring
  rw [sum_Ico_concatenateGrowingBlocks _ X hab]
  have hTriangle := (abs_add_le (∑ i ∈ Finset.Ico k l, ∑ j : Fin d, X i j)
      (growingBlockPrefix (fun _ : ℕ => hd) X b - growingBlockPrefix (fun _ : ℕ => hd) X a)).trans
    (add_le_add hDev ((abs_sub _ _).trans (add_le_add hPrefixB hPrefixA)))
  refine hTriangle.trans ?_
  unfold blockIntervalThreshold coefficientIntervalThreshold
  linarith only [hRoot]

end KacFiniteMomentLimitSet
