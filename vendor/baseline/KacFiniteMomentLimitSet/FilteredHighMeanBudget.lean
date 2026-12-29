import KacFiniteMomentLimitSet.PolynomialExpDominance
import KacFiniteMomentLimitSet.ShortKernelLogDecay
import KacFiniteMomentLimitSet.GaussianJetNormBound

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem norm_finset_sum_smul_le_of_square_budgets
    {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Finset ι) (a : ι → ℝ) (v : ι → V) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hA : (∑ i ∈ D, a i ^ 2) ≤ M ^ 2) (hV : (∑ i ∈ D, ‖v i‖ ^ 2) ≤ L ^ 2) :
    ‖∑ i ∈ D, a i • v i‖ ≤ M * L := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM hL)).mp
  refine (norm_finset_sum_smul_sq_le D a v).trans ?_
  rw [mul_pow]
  exact mul_le_mul hA hV (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg M)

theorem eventually_high_kernel_mean_scale_small {M : ℝ} (hM : 0 ≤ M) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ h : ℕ, H ≤ (h : ℝ) →
      M * (Real.sqrt (32 * (h : ℝ)) * Real.exp ((h : ℝ) / 8) * (1 / 8 : ℝ) ^ h) ≤
        Real.exp (-(h : ℝ) / 32) := by
  obtain ⟨H, hH, hDom⟩ := exists_exp_dominates_shifted_power
    (show 0 ≤ 6 * M by positivity) (by norm_num : (0 : ℝ) < 27 / 32) 1
  refine ⟨H, hH, ?_⟩
  intro h hLarge
  have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hSqrt : Real.sqrt (32 * (h : ℝ)) ≤ 6 * (1 + (h : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_nonneg (h : ℝ), hh]
  have hPower : (1 / 8 : ℝ) ^ h ≤ Real.exp (-(h : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) h).trans
      (one_fourth_pow_le_exp_neg h)
  calc
    _ ≤ (6 * M * (1 + (h : ℝ))) * Real.exp (-(7 / 8 : ℝ) * (h : ℝ)) := by
      calc
        _ ≤ M * ((6 * (1 + (h : ℝ))) * Real.exp ((h : ℝ) / 8) * Real.exp (-(h : ℝ))) := by gcongr
        _ = (6 * M * (1 + (h : ℝ))) * (Real.exp ((h : ℝ) / 8) * Real.exp (-(h : ℝ))) := by ring
        _ = _ := by
          rw [← Real.exp_add, show (h : ℝ) / 8 + -(h : ℝ) = -(7 / 8 : ℝ) * (h : ℝ) by ring]
    _ ≤ Real.exp ((27 / 32 : ℝ) * (h : ℝ)) * Real.exp (-(7 / 8 : ℝ) * (h : ℝ)) :=
      mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hDom (h : ℝ) hLarge) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
