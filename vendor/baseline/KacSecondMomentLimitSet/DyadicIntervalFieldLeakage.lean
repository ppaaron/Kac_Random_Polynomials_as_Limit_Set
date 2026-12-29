import KacSecondMomentLimitSet.DyadicUnitFieldLeakage
import KacSecondMomentLimitSet.LagBandIntervalField

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem lag_band_interval_unit_sum (a : ℕ → ℝ) {k l : ℕ} (hkl : k ≤ l) (z : ℂ) :
    lagBandIntervalField a (2^k) (2^l) z =
      ∑ j ∈ Finset.Ico k l, lagBandComplexField a (2^j) (2^j-1) z := by
  have hEnd : k+(l-k) = l := Nat.add_sub_of_le hkl
  have h := lag_band_interval_dyadic_decomposition a k (l-k) z
  rw [hEnd] at h
  rw [sum_Ico_eq_sum_range]
  simpa only [Nat.add_comm] using h

theorem dyadic_other_interval_field_bound {k a b l : ℕ}
    (hka : k ≤ a) (hab : a ≤ b) (hbl : b ≤ l) {ξ : ℕ → ℝ} {σ H g : ℝ}
    (hH : 0 ≤ H)
    (hPrefix : ∀ j ∈ Finset.Ico k l, ∀ n ≤ 2^j,
      |∑ i ∈ range n, σ^(2^j+i)*ξ (2^j+i)| ≤ H*Real.sqrt (((2^j : ℕ) : ℝ)+1))
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4)
    (hLeft : ((1/2)*Real.log 2)*(a : ℝ)+g ≤ z.re)
    (hRight : z.re ≤ ((1/2)*Real.log 2)*(b : ℝ)-g) :
    ‖lagBandIntervalField (signedKacCoefficients σ ξ) (2^k) (2^a) z+
      lagBandIntervalField (signedKacCoefficients σ ξ) (2^b) (2^l) z‖ ≤
      (72*Real.exp 2)*H*(1+2/((1/2)*Real.log 2))*Real.exp (-g) := by
  have hDisj : Disjoint (Finset.Ico k a) (Finset.Ico b l) := by
    apply Finset.disjoint_left.mpr
    intro j hj₁ hj₂
    have h₁ := mem_Ico.mp hj₁
    have h₂ := mem_Ico.mp hj₂
    omega
  rw [lag_band_interval_unit_sum _ hka,lag_band_interval_unit_sum _ hbl,←sum_union hDisj]
  apply dyadic_unit_field_far_sum_bound _ hH _ _ hx hy hLeft hRight
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact Or.inl (mem_Ico.mp hj).2.le
    · exact Or.inr (mem_Ico.mp hj).1
  · intro j hj
    apply hPrefix j
    rcases mem_union.mp hj with hj | hj
    · exact mem_Ico.mpr ⟨(mem_Ico.mp hj).1,lt_of_lt_of_le (mem_Ico.mp hj).2 (hab.trans hbl)⟩
    · exact mem_Ico.mpr ⟨hka.trans (hab.trans (mem_Ico.mp hj).1),(mem_Ico.mp hj).2⟩

end KacSecondMomentLimitSet
