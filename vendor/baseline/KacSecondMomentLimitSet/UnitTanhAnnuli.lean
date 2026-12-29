import KacFiniteMomentLimitSet.BetweenDyadicAnnulusCover
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def unitTanhAnnulusBase (u : ℝ) : ℕ := ⌊2 * (u - 2) / Real.log 2⌋₊

noncomputable def unitTanhAnnuli (u : ℝ) : Finset ℕ :=
  Finset.Icc (unitTanhAnnulusBase u) (unitTanhAnnulusBase u + 15)

theorem unitTanhAnnuli_card (u : ℝ) : (unitTanhAnnuli u).card = 16 := by
  simp only [unitTanhAnnuli, Nat.card_Icc]
  omega

theorem unitTanhAnnulusBase_log_bounds {u : ℝ} (hu : 2 ≤ u) :
    (unitTanhAnnulusBase u : ℝ) * Real.log 2 ≤ 2 * (u - 2) ∧
      2 * (u - 2) < ((unitTanhAnnulusBase u : ℝ) + 1) * Real.log 2 := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNonneg : 0 ≤ 2 * (u - 2) / Real.log 2 := div_nonneg (by linarith only [hu]) hLog.le
  exact ⟨(le_div_iff₀ hLog).mp (Nat.floor_le hNonneg),
    (div_lt_iff₀ hLog).mp (Nat.lt_floor_add_one _)⟩

theorem inverse_dyadic_power_eq_exp (r : ℕ) :
    1 / (2 : ℝ) ^ r = Real.exp (-((r : ℝ) * Real.log 2)) := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp only [one_div]

theorem unit_tanh_interval_subset_annuli {u : ℝ} (hu : 2 ≤ u) :
    Icc (Real.tanh u) (Real.tanh (u + 1)) ⊆
      ⋃ r ∈ unitTanhAnnuli u,
        (fun t : ℝ => Real.exp (-t)) '' Icc (1 / (2 : ℝ) ^ r) (2 / (2 : ℝ) ^ r) := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBase := unitTanhAnnulusBase_log_bounds hu
  have hLo : 2 * (u + 1) ≤ Real.log 2 * ((unitTanhAnnulusBase u + 15 : ℕ) : ℝ) := by
    push_cast
    linarith only [hBase.2, Real.log_two_gt_d9]
  have hFour : 4 < Real.exp 4 := by have hh := Real.add_one_le_exp (4 : ℝ); linarith only [hh]
  have hHi : 4 * Real.exp (-2 * u) < 1 / (2 : ℝ) ^ unitTanhAnnulusBase u := by
    rw [inverse_dyadic_power_eq_exp]
    calc
      _ < Real.exp 4 * Real.exp (-2 * u) := mul_lt_mul_of_pos_right hFour (Real.exp_pos _)
      _ = Real.exp (4 - 2 * u) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hBase.1])
  exact tanh_window_subset_dyadic_annuli_between (by linarith only [hu]) (by linarith only [hu])
    (inverse_dyadic_power_le_exp hLo) hHi

theorem unit_tanh_annuli_scale_bounds {u : ℝ} (hu : 2 ≤ u) {r : ℕ} (hr : r ∈ unitTanhAnnuli u) :
    Real.exp (2 * u - 5) ≤ (2 : ℝ) ^ r ∧
      (2 : ℝ) ^ r ≤ 32768 * Real.exp (2 * u - 4) := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBase := unitTanhAnnulusBase_log_bounds hu
  have hIndex := Finset.mem_Icc.mp hr
  have hLow : (unitTanhAnnulusBase u : ℝ) ≤ r := Nat.cast_le.mpr hIndex.1
  have hHigh : (r : ℝ) ≤ (unitTanhAnnulusBase u : ℝ) + 15 := by exact_mod_cast hIndex.2
  have hPow : (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hPow]
  constructor
  · apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hLow hLog.le
    linarith only [hBase.2, hh, Real.log_two_lt_d9]
  · calc
      _ ≤ Real.exp (15 * Real.log 2 + (2 * u - 4)) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right hHigh hLog.le
        nlinarith only [hh, hBase.1]
      _ = _ := by
        rw [Real.exp_add]
        have hFifteen : Real.exp (15 * Real.log 2) = (2 : ℝ) ^ 15 := by
          rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) from rfl, Real.exp_nat_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [hFifteen]
        norm_num

end KacSecondMomentLimitSet
