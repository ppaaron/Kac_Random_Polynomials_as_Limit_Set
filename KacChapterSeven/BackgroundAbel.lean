import KacChapterSeven.InjectedDominance
import KacChapterSeven.RecoveredCount

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def abelCost (K n : ℕ) := 14*padU K + 280*(2*padE K+6*logHorizon n)

theorem match_prefix {K n : ℕ} {x g : Path} (hm : gaussianMatch K n x g)
    (hg : signedRootPrefix n g) {σ : ℝ} (hσ : |σ|=1) :
    ∀ k ≤ n+1, |∑ i ∈ Finset.range k, signedKacCoefficients σ x i| ≤
      padU K + (2*padE K + 6*logHorizon n)*Real.sqrt ((k:ℝ)+1) := by
  intro k hk
  let S (y : Path) := ∑ i ∈ Finset.range k, signedKacCoefficients σ y i
  have he : S x - S g = kacSignedPrefixDifference x g σ k := by
    simp only [S,kacSignedPrefixDifference,signedKacCoefficients,mul_sub,Finset.sum_sub_distrib]
  have h := abs_sub_abs_le_abs_sub (S x) (S g)
  rw [he] at h
  have hu : |S g| ≤ 6*logHorizon n*Real.sqrt ((k:ℝ)+1) := hg σ hσ _ hk
  have hp : 0 ≤ padE K := by unfold padE padScale; positivity
  change |S x| ≤ _
  linarith only [h,hu,hm σ hσ _ hk,mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (show (k:ℝ) ≤ k+1 by linarith)) hp]

theorem match_eval {K n : ℕ} {x g : Path} (hm : gaussianMatch K n x g)
    (hg : signedRootPrefix n g) {σ p : ℝ} (hσ : |σ|=1)
    (hp : 0 < p) (hp' : p < 1) :
    Real.sqrt p * |kacEval x n (σ * markPoint p)| ≤ abelCost K n := by
  let y := markPoint p
  obtain ⟨hy,hy',_⟩ := markPoint_bounds hp hp'
  have hy₁ : y ∈ Ioo (-1:ℝ) 1 := ⟨by linarith only [show 0 < y from hy],
    hy'.trans_lt (sub_lt_self _ hp)⟩
  have hv : kacEval (signedKacCoefficients σ x) n y = kacEval x n (σ*y) := by
    unfold kacEval signedKacCoefficients
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,mul_comm (σ^i),mul_assoc]
  have hU : 0 ≤ padU K := by unfold padU padScale; positivity
  have hE : 0 ≤ 2*padE K+6*logHorizon n := by
    have := horizon_pos n
    unfold padE padScale
    positivity
  have ht := Real.artanh_nonneg (show 0 ≤ y from hy.le)
  have h := (kacSechEval_value_and_deriv_le_of_affine_sqrt_prefix ht hU hE
    (match_prefix hm hg hσ)).1
  rw [kacSechEval,Real.cosh_artanh hy₁,Real.tanh_artanh hy₁,hv,one_div,inv_inv,
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hs : p ≤ 1-y^2 := by
    have hh := mul_le_of_le_one_right (show 0 ≤ y from hy.le) hy₁.2.le
    linarith only [hh,show y ≤ 1-p from hy']
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (abs_nonneg _)).trans
    (h.trans (add_le_add (mul_le_of_le_one_right (by positivity) he) le_rfl))

end KacChapterSeven
