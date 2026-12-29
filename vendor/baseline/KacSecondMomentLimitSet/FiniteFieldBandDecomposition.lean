import KacSecondMomentLimitSet.FiniteIidKacField
import KacSecondMomentLimitSet.LagBandIntervalField
import KacSecondMomentLimitSet.FreshOutsideLagSet

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem finite_iid_kac_field_union (J T : Finset ℕ) (hDisj : Disjoint J T) (σ : ℝ) (ξ : ℕ → ℝ) (z : ℂ) :
    finiteIidKacField (J ∪ T) σ ξ z = finiteIidKacField J σ ξ z+finiteIidKacField T σ ξ z := by
  exact Finset.sum_union hDisj

theorem finite_iid_kac_field_interval (m M : ℕ) (σ : ℝ) (ξ : ℕ → ℝ) (z : ℂ) :
    finiteIidKacField (Finset.Ico m M) σ ξ z = lagBandIntervalField (signedKacCoefficients σ ξ) m M z := by
  simp only [finiteIidKacField,lagBandIntervalField,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [signedKacCoefficients,Complex.ofReal_mul]
  ring

theorem profile_band_interval_decomposition {S : ℕ} (hS : 1 ≤ S) (a : ℕ → ℝ) (k B : ℕ) (z : ℂ) :
    lagBandIntervalField a (2^k) (profileBandLagStart k S B) z =
      ∑ i ∈ range B, lagBandComplexField a (profileBandLagStart k S i) (dyadicLagBandLength (k+S*i) S) z := by
  induction B with
  | zero => simp only [profileBandLagStart,Nat.mul_zero,Nat.add_zero,lagBandIntervalField,Ico_self,sum_empty,mul_zero,range_zero]
  | succ B ih =>
    rw [sum_range_succ]
    have hLow : 2^k ≤ profileBandLagStart k S B := by
      simpa only [profileBandLagStart,Nat.mul_zero,Nat.add_zero] using profile_band_lag_start_mono k S (Nat.zero_le B)
    have hHigh := profile_band_lag_start_mono k S (Nat.le_succ B)
    rw [lag_band_interval_field_add a hLow hHigh z,ih]
    congr 1
    rw [lag_band_field_eq_interval_field]
    have hLen : profileBandLagStart k S B+dyadicLagBandLength (k+S*B) S+1 = profileBandLagStart k S (B+1) := by
      simpa only [profileBandLagLength,←Nat.add_assoc] using profile_band_lag_length_eq hS k B
    rw [hLen]

theorem fresh_finite_field_band_decomposition {S : ℕ} (hS : 1 ≤ S) (n start k B : ℕ)
    (hEnd : profileBandLagStart k S B ≤ n-start+1) (σ : ℝ) (ξ : ℕ → ℝ) (z : ℂ) :
    finiteIidKacField (range (n-start+1)) σ ξ z =
      finiteIidKacField (freshOutsideLags n start k S B) σ ξ z+
        ∑ i : Fin B, lagBandComplexField (signedKacCoefficients σ ξ) (profileBandLagStart k S i.val)
          (dyadicLagBandLength (k+S*i.val) S) z := by
  have hDisj : Disjoint (freshOutsideLags n start k S B) (Finset.Ico (2^k) (profileBandLagStart k S B)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hBand
    exact (mem_sdiff.mp hj).2 hBand
  rw [←fresh_lag_partition n start k S B hEnd,finite_iid_kac_field_union _ _ hDisj,
    finite_iid_kac_field_interval,profile_band_interval_decomposition hS]
  exact congrArg (fun v : ℂ => finiteIidKacField (freshOutsideLags n start k S B) σ ξ z+v)
    (Fin.sum_univ_eq_sum_range (fun i => lagBandComplexField (signedKacCoefficients σ ξ)
      (profileBandLagStart k S i) (dyadicLagBandLength (k+S*i) S) z) B).symm

end KacSecondMomentLimitSet
