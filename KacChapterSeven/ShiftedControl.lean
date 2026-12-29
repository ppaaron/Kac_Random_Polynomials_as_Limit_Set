import KacChapterSeven.StripCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem SignedIntervals.prefix {x g : Path} {n j : ℕ} {U E β : ℝ}
    (h : SignedIntervals n U E x g) (hj : j ≤ n) (hb : |β| ≤ 1) :
    |∑ i ∈ Finset.range j, (-1:ℝ)^i * (x i + β - g i)| ≤ U + E * Real.sqrt j + 1 := by
  have hp := h (-1) (by norm_num) 0 j (Nat.zero_le _) hj
  simp only [kacSignedIntervalDifference,Nat.Ico_zero_eq_range,Nat.sub_zero] at hp
  simp_rw [show ∀ i, (-1:ℝ)^i*(x i + β - g i)=(-1:ℝ)^i*(x i-g i)+(-1:ℝ)^i*β by intro i; ring]
  rw [Finset.sum_add_distrib,←Finset.sum_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add hp
  rw [abs_mul]
  exact mul_le_one₀ (alternating_sum_le _) (abs_nonneg _) hb

theorem SignedIntervals.tapered_error {x g : Path} {n : ℕ} {U E β : ℝ}
    (h : SignedIntervals n U E x g) (hn : 0 < n) (he : 0 ≤ E) (hb : |β| ≤ 1) :
    ∀ j ≤ n+1, |∑ i ∈ Finset.range j, (tiltedPath n β x i - tapered n g i)| ≤
      3*(U + E * Real.sqrt n + 1) := by
  have hv (i : ℕ) : tiltedPath n β x i - tapered n g i =
      tapered n (fun k => x k + β - g k) i := by simp only [tiltedPath,tapered,mul_sub]
  simp_rw [hv]
  apply tapered_partial hn
  intro j hj
  exact (h.prefix hj hb).trans (by gcongr)

theorem SignedIntervals.tapered_value {x g : Path} {n : ℕ} {U E β y : ℝ}
    (h : SignedIntervals n U E x g) (hn : 0 < n) (he : 0 ≤ E) (hb : |β| ≤ 1)
    (hy : y ∈ Icc 0 1) :
    |kacEval (tiltedPath n β x) n y - kacEval (tapered n g) n y| ≤
      3*(U + E * Real.sqrt n + 1) := by
  have hh := abs_kacEval_le_of_abs_prefix (ξ := fun i => tiltedPath n β x i - tapered n g i)
    (n := n) hy (h.tapered_error hn he hb)
  simpa only [kacEval,sub_mul,Finset.sum_sub_distrib] using hh

def alternatingLoss (T : ℝ) (n : ℕ) :=
  {g : Path | ∃ j ≤ n, T * Real.sqrt ((n:ℝ)+1) ≤
    |∑ i ∈ Finset.range j, (-1:ℝ)^i * g i|}

theorem alternating_loss_bound (n : ℕ) {T : ℝ} (ht : 4 ≤ T) :
    gaussianCoefficientMeasure.real (alternatingLoss T n) ≤ 4*Real.exp (-T^2/8) := by
  apply le_trans _ (KacSecondMomentLimitSet.gaussian_prefix_maximal_subgaussian_tail n ht)
  exact KacFiniteMomentLimitSet.measureReal_preimage_le_of_preserving alternating_gaussian
    {g | ∃ j ≤ n, T*Real.sqrt ((n:ℝ)+1) ≤
      |KacSecondMomentLimitSet.realPrefixSum gaussianCoefficient j g|}

end KacChapterSeven
