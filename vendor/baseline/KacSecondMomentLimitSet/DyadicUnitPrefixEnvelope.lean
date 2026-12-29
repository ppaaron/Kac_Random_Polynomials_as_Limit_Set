import KacSecondMomentLimitSet.GaussianBlockPrefixEnvelope
import KacSecondMomentLimitSet.FiniteLagBandVector
import KacSecondMomentLimitSet.DyadicLagBandGeometry

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def DyadicUnitPrefixEnvelope (β : Bool → ℝ) (k s : ℕ) (H : ℝ) (ξ : ℕ → ℝ) : Prop :=
  ∀ r < s, ∀ t : Bool, ∀ j ≤ 2^(k+r),
    |∑ i ∈ range j, β t^(2^(k+r)+i)*ξ (2^(k+r)+i)| ≤ H*Real.sqrt (((2^(k+r) : ℕ) : ℝ)+1)

def DyadicUnitPrefixCertificate (β : Bool → ℝ) (k s : ℕ) (H : ℝ)
    (v : Fin (dyadicLagBandLength k s+1) → ℝ) : Prop :=
  ∃ ξ : ℕ → ℝ, lagBandVector (2^k) (dyadicLagBandLength k s) ξ = v ∧ DyadicUnitPrefixEnvelope β k s H ξ

theorem gaussian_dyadic_unit_prefix_envelope (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1)
    (k s : ℕ) {H : ℝ} (hH : 4 ≤ H) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤
      8*(s : ℝ)*Real.exp (-H^2/8) ∧ ∀ g ∉ E, DyadicUnitPrefixEnvelope β k s H g := by
  obtain ⟨E,hE,hProb,hGood⟩ := gaussian_finite_block_prefix_envelope (range s)
    (fun r => 2^(k+r)) (fun r => 2^(k+r)) hH
  refine ⟨E,hE,by simpa only [card_range] using hProb,?_⟩
  intro g hg r hr t j hj
  exact (hGood g hg r (mem_range.mpr hr) (β t) (hβ t) j hj).le

theorem finite_band_signed_prefix_transfer {ξ g : ℕ → ℝ} {σ A H : ℝ} {M m j : ℕ}
    (hPrefix : ∀ i ≤ M, |kacSignedPrefixDifference ξ g σ i| ≤ H) (hEnd : m+j ≤ M)
    (hGaussian : |∑ i ∈ range j, σ^(m+i)*g (m+i)| ≤ A) :
    |∑ i ∈ range j, σ^(m+i)*ξ (m+i)| ≤ A+2*H := by
  have hDiff := finite_band_signed_prefix_difference_bound hPrefix m j hEnd
  have hSum : (∑ i ∈ range j, σ^(m+i)*ξ (m+i)) =
      (∑ i ∈ range j, σ^(m+i)*g (m+i))+(∑ i ∈ range j, σ^(m+i)*(ξ (m+i)-g (m+i))) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hSum]
  exact (abs_add_le _ _).trans (add_le_add hGaussian hDiff)

theorem dyadic_unit_prefix_transfer {β : Bool → ℝ} {k s : ℕ} {ξ g : ℕ → ℝ} {u H : ℝ}
    (hu : 0 ≤ u) (hSmall : 2*u*Real.sqrt ((2^s : ℕ) : ℝ) ≤ H)
    (hPrefix : ∀ i ≤ 2^(k+s), ∀ t : Bool,
      |kacSignedPrefixDifference ξ g (β t) i| ≤ u*Real.sqrt ((2^(k+s) : ℕ) : ℝ))
    (hGaussian : DyadicUnitPrefixEnvelope β k s H g) : DyadicUnitPrefixEnvelope β k s (2*H) ξ := by
  intro r hr t j hj
  have hPow : (2 : ℕ)^(k+r+1) ≤ 2^(k+s) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hEnd : 2^(k+r)+j ≤ 2^(k+s) := by
    have hTwo : (2 : ℕ)^(k+r+1) = 2^(k+r)*2 := by rw [pow_succ]
    omega
  have hBase : (2 : ℕ)^k ≤ 2^(k+r) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hScale : ((2^(k+s) : ℕ) : ℝ) ≤ ((2^s : ℕ) : ℝ)*(((2^(k+r) : ℕ) : ℝ)+1) := by
    rw [pow_add,Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : (2 : ℕ)^k ≤ 2^(k+r)+1)) (Nat.cast_nonneg _)
  have hSqrt := Real.sqrt_le_sqrt hScale
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hSqrt
  have hError : 2*(u*Real.sqrt ((2^(k+s) : ℕ) : ℝ)) ≤ H*Real.sqrt (((2^(k+r) : ℕ) : ℝ)+1) := by
    calc
      _ ≤ (2*u)*(Real.sqrt ((2^s : ℕ) : ℝ)*Real.sqrt (((2^(k+r) : ℕ) : ℝ)+1)) := by
        nlinarith only [mul_le_mul_of_nonneg_left hSqrt (show 0 ≤ 2*u by positivity)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hSmall (Real.sqrt_nonneg (((2^(k+r) : ℕ) : ℝ)+1))
        nlinarith only [h]
  have h := finite_band_signed_prefix_transfer (fun i hi => hPrefix i hi t) hEnd (hGaussian r hr t j hj)
  nlinarith only [h,hError]

end KacSecondMomentLimitSet
