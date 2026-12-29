import KacSecondMomentLimitSet.DyadicUnitPrefixEnvelope

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem lag_band_vector_eq_implies_coefficients_eq {ξ g : ℕ → ℝ} {m N : ℕ}
    (h : lagBandVector m N ξ = lagBandVector m N g) {i : ℕ} (hi₀ : m ≤ i) (hi₁ : i < m+N+1) :
    ξ i = g i := by
  have hIndex : i-m < N+1 := by omega
  have hValue := congrFun h ⟨i-m,hIndex⟩
  simpa only [lagBandVector,Nat.add_sub_of_le hi₀] using hValue

theorem dyadic_unit_prefix_envelope_congr {β : Bool → ℝ} {k s : ℕ} (hs : 1 ≤ s)
    {H : ℝ} {ξ g : ℕ → ℝ}
    (hSame : lagBandVector (2^k) (dyadicLagBandLength k s) ξ =
      lagBandVector (2^k) (dyadicLagBandLength k s) g)
    (hG : DyadicUnitPrefixEnvelope β k s H g) : DyadicUnitPrefixEnvelope β k s H ξ := by
  intro r hr t j hj
  have hSum : (∑ i ∈ range j, β t^(2^(k+r)+i)*ξ (2^(k+r)+i)) =
      ∑ i ∈ range j, β t^(2^(k+r)+i)*g (2^(k+r)+i) := by
    apply sum_congr rfl
    intro i hi
    have hLow : (2 : ℕ)^k ≤ 2^(k+r) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hUpper : (2 : ℕ)^(k+r+1) ≤ 2^(k+s) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hEnd : 2^(k+r)+i < 2^(k+s) := by
      rw [pow_succ] at hUpper
      have hi' := mem_range.mp hi
      omega
    rw [lag_band_vector_eq_implies_coefficients_eq hSame (by omega)
      (by simpa only [dyadic_lag_band_degree hs] using hEnd)]
  rw [hSum]
  exact hG r hr t j hj

theorem dyadic_unit_prefix_certificate_apply {β : Bool → ℝ} {k s : ℕ} (hs : 1 ≤ s) {H : ℝ}
    {ξ : ℕ → ℝ} (h : DyadicUnitPrefixCertificate β k s H
      (lagBandVector (2^k) (dyadicLagBandLength k s) ξ)) : DyadicUnitPrefixEnvelope β k s H ξ := by
  obtain ⟨g,hSame,hG⟩ := h
  exact dyadic_unit_prefix_envelope_congr hs hSame.symm hG

end KacSecondMomentLimitSet
