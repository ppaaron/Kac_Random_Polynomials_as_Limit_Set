import KacChapterSeven.ShortTruncation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def earlyCost (m : ℕ) (x y : Path) :=
  ∑ i ∈ Finset.range (m+1), |x i - y i| / Real.sqrt ((i:ℝ)+1)

def recovered (K n m : ℕ) (x y : Path) :=
  (∀ i ≤ n, |y i| ≤ (m:ℝ)+1) ∧ earlyCost m x y ≤ padE K

def gaussianMatch (K n : ℕ) (x g : Path) :=
  ∀ σ : ℝ, |σ| = 1 → ∀ j ≤ n+1,
    |kacSignedPrefixDifference x g σ j| ≤ padU K + 2*padE K * Real.sqrt j

theorem backgroundClose.both {K n : ℕ} {x : Path} {g : BiPath}
    (h : backgroundClose K x g) (hn : n < 2*K) :
    gaussianMatch K n x (gaussianForwardCoefficients g) ∧
    gaussianMatch K n (reverseKacCoefficients n x) (gaussianBackwardCoefficients n g) := by
  constructor
  · intro σ hσ j hj
    simpa only [kacSignedPrefixDifference,kacSignedIntervalDifference,Nat.Ico_zero_eq_range,
      Nat.sub_zero] using h σ hσ 0 j (Nat.zero_le j) (by omega)
  · intro σ hσ j hj
    have he : kacSignedPrefixDifference (reverseKacCoefficients n x)
        (gaussianBackwardCoefficients n g) σ j =
        kacSignedPrefixDifference (reverseKacCoefficients n x)
          (reverseKacCoefficients n (gaussianForwardCoefficients g)) σ j := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
      simp [reverseKacCoefficients,gaussianBackwardCoefficients,gaussianForwardCoefficients,
        Int.ofNat_sub hi']
    rw [he,abs_kacSignedPrefixDifference_reverse_eq_interval _ _ hσ hj]
    have hv := h σ hσ (n+1-j) (n+1) (Nat.sub_le _ _) hn
    rwa [Nat.sub_sub_self hj] at hv

theorem early_cost_controls {m j : ℕ} {x y : Path} (hj : j ≤ m+1) {σ : ℝ} (hσ : |σ|=1) :
    |kacSignedPrefixDifference x y σ j| ≤ earlyCost m x y * Real.sqrt ((j:ℝ)+1) := by
  unfold kacSignedPrefixDifference earlyCost
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow,hσ,one_pow,one_mul]
  have h : Real.sqrt ((i:ℝ)+1) ≤ Real.sqrt ((j:ℝ)+1) := by
    have := (Finset.mem_range.mp hi).le
    gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left h
    (show 0 ≤ |x i-y i| / Real.sqrt ((i:ℝ)+1) by positivity))
  rw [div_mul_cancel₀ _ (by positivity)]

theorem recovered_prefix {K n m : ℕ} (hm : m ≤ n) {x y g : Path} (hg : gaussianMatch K n x g)
    (h : recovered K n m x y) {σ : ℝ} (hσ : |σ|=1) :
    ∀ j ≤ m+1, |∑ i ∈ Finset.range j, (signedKacCoefficients σ g i -
      signedKacCoefficients σ y i)| ≤ padU K + 3*padE K * Real.sqrt ((j:ℝ)+1) := by
  intro j hj
  have hp : 0 ≤ padE K := by unfold padE padScale; positivity
  have hh := hg σ hσ j (by omega)
  have hc := (early_cost_controls (x:=x) (y:=y) hj hσ).trans
    (mul_le_mul_of_nonneg_right h.2 (Real.sqrt_nonneg _))
  have he : (∑ i ∈ Finset.range j, (signedKacCoefficients σ g i - signedKacCoefficients σ y i)) =
      kacSignedPrefixDifference x y σ j - kacSignedPrefixDifference x g σ j := by
    unfold signedKacCoefficients kacSignedPrefixDifference
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  apply (abs_sub _ _).trans
  have hs := Real.sqrt_le_sqrt (show (j:ℝ) ≤ j+1 by linarith)
  linarith only [hc,hh,mul_le_mul_of_nonneg_left hs hp]

end KacChapterSeven
