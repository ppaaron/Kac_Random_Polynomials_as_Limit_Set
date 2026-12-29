import KacSecondMomentLimitSet.SignedPrefixEvents

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem finite_band_signed_prefix_difference (ξ g : ℕ → ℝ) (σ : ℝ) (m k : ℕ) :
    (∑ i ∈ range k, σ^(m+i)*(ξ (m+i)-g (m+i))) =
      kacSignedPrefixDifference ξ g σ (m+k)-kacSignedPrefixDifference ξ g σ m := by
  simp only [kacSignedPrefixDifference,sum_range_add]
  ring

theorem finite_band_signed_prefix_difference_bound {ξ g : ℕ → ℝ} {σ H : ℝ} {M : ℕ}
    (hPrefix : ∀ j ≤ M, |kacSignedPrefixDifference ξ g σ j| ≤ H)
    (m k : ℕ) (hmk : m+k ≤ M) :
    |∑ i ∈ range k, σ^(m+i)*(ξ (m+i)-g (m+i))| ≤ 2*H := by
  rw [finite_band_signed_prefix_difference]
  exact (abs_sub_le _ 0 _).trans (by
    have h₁ := hPrefix (m+k) hmk
    have h₂ := hPrefix m (by omega)
    simpa only [sub_zero,zero_sub,abs_neg] using (add_le_add h₁ h₂).trans_eq (by ring))

end KacSecondMomentLimitSet
