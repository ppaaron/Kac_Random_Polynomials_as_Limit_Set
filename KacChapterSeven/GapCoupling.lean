import KacChapterSeven.SignedMarginal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def gapBudget (L : ℝ) (k : ℕ) :=
  1 + 2*gapHeight L k + 9*third (gaussianReal 0 1)

theorem gap_marginal {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (k : ℕ) : MarginalBound (gapLaw m b k) (gapBudget L k) := by
  have ht := third_nonneg (gaussianReal 0 1)
  obtain ⟨hm,hv,hi,hb⟩ := gapLaw_moments hp hL k
  refine ⟨?_,gap_laplace hp hL k ?_,hm,hv,hi,?_⟩
  · unfold gapBudget
    linarith only [ht,gapHeight_pos L k]
  · unfold gapBudget gapHeight
    linarith only [ht,Real.exp_pos (gapStart L k/2),
      mul_le_mul_of_nonneg_right (one_le_pow₀ (width_ge k) (n:=2))
        (Real.exp_pos (gapStart L k/2)).le]
  · unfold gapBudget
    linarith only [hb]

def gapOffset (L : ℝ) (P n k : ℕ) := 2*(gapBudget L k*logHorizon n^gapPower P)
def gapSlope (P n : ℕ) := 2*((logHorizon n ^ P)⁻¹)

/-- A separate, signed Gaussian comparison for each complete cluster prefix.
The probability estimate is uniform over the gap index, including a moving final gap. -/
theorem gap_signed_coupling {m b : Path} {L : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∃ Q, CoupledToGaussian (gapLaw m b k) Q ∧
      Q.real (signedMiss n (gapOffset L P n k) (gapSlope P n)) ≤
        12*((n:ℝ)+2)^(-6:ℝ) := by
  filter_upwards [signed_marginal_control P] with n hn
  intro k
  letI := gapLaw_prob (all_scales hp (by linarith)) b k
  exact hn _ _ (gap_marginal hp hL k)

end KacChapterSeven
