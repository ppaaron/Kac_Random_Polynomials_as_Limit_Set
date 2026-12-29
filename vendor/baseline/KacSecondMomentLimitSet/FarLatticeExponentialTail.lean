import KacFiniteMomentLimitSet.GeometricBlockWeights

set_option autoImplicit false

open Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem far_lattice_exponential_tail (S : Finset ℕ) {k l : ℕ} {q g x : ℝ} (hq : 0 < q)
    (hLeft : q*(k : ℝ)+g ≤ x) (hRight : x ≤ q*(l : ℝ)-g)
    (hOutside : ∀ j ∈ S, j ≤ k ∨ l ≤ j) :
    (∑ j ∈ S, Real.exp (-|x-q*(j : ℝ)|)) ≤ 2*(1+2/q)*Real.exp (-g) := by
  have hOne (j : ℕ) (hj : j ∈ S) : Real.exp (-|x-q*(j : ℝ)|) ≤
      Real.exp (-g)*(Real.exp (-q*|(k : ℝ)-(j : ℝ)|)+Real.exp (-q*|(l : ℝ)-(j : ℝ)|)) := by
    rcases hOutside j hj with hLow | hHigh
    · have hAbs : |(k : ℝ)-(j : ℝ)| = (k : ℝ)-(j : ℝ) := abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLow))
      have hDistance : g+q*|(k : ℝ)-(j : ℝ)| ≤ |x-q*(j : ℝ)| := by
        rw [hAbs]
        nlinarith only [hLeft,le_abs_self (x-q*(j : ℝ))]
      calc
        _ ≤ Real.exp (-g)*Real.exp (-q*|(k : ℝ)-(j : ℝ)|) := by
          rw [←Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hDistance])
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
    · have hAbs : |(l : ℝ)-(j : ℝ)| = (j : ℝ)-(l : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hHigh))]
        ring
      have hDistance : g+q*|(l : ℝ)-(j : ℝ)| ≤ |x-q*(j : ℝ)| := by
        rw [hAbs]
        nlinarith only [hRight,neg_le_abs (x-q*(j : ℝ))]
      calc
        _ ≤ Real.exp (-g)*Real.exp (-q*|(l : ℝ)-(j : ℝ)|) := by
          rw [←Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hDistance])
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le
  calc
    _ ≤ ∑ j ∈ S, Real.exp (-g)*(Real.exp (-q*|(k : ℝ)-(j : ℝ)|)+Real.exp (-q*|(l : ℝ)-(j : ℝ)|)) :=
      sum_le_sum hOne
    _ = Real.exp (-g)*((∑ j ∈ S, Real.exp (-q*|(k : ℝ)-(j : ℝ)|))+
        (∑ j ∈ S, Real.exp (-q*|(l : ℝ)-(j : ℝ)|))) := by rw [←mul_sum,sum_add_distrib]
    _ ≤ Real.exp (-g)*((1+2/q)+(1+2/q)) := mul_le_mul_of_nonneg_left
      (add_le_add (finite_exponential_distance_sum S k hq) (finite_exponential_distance_sum S l hq)) (Real.exp_pos _).le
    _ = _ := by ring

end KacSecondMomentLimitSet
