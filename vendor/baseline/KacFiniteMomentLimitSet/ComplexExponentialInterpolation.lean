import KacFiniteMomentLimitSet.ComplexPowerInterpolation
import KacFiniteMomentLimitSet.ComplexInterpolationGeometry

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def complexExponentialSum {k : ℕ} (a : Fin k → ℂ) (rate : Fin k → ℝ) (z : ℂ) : ℂ :=
  ∑ l, a l * Complex.exp (-(rate l : ℂ) * z)

set_option maxHeartbeats 1000000 in
theorem complex_exponential_one_sided_interpolation {k : ℕ} (a : Fin k → ℂ) (rate : Fin k → ℝ)
    (hrate : ∀ l, 0 ≤ rate l) {x M : ℝ} (hx : 0 < x) (hM : 0 ≤ M) {z : ℂ}
    (hz : ‖z - (x : ℂ)‖ ≤ x / 20)
    (hSamples : ∀ j : Fin k,
      ‖complexExponentialSum a rate ((4 * x / 5 + (j.val : ℝ) * (x / (20 * (k : ℝ))) : ℝ) : ℂ)‖ ≤ M) :
    ‖complexExponentialSum a rate z‖ ≤ powerInterpolationConstant k * M := by
  classical
  by_cases hk : k = 0
  · subst k
    simpa only [complexExponentialSum, Fin.sum_univ_zero, norm_zero] using
      mul_nonneg (powerInterpolationConstant_nonneg 0) hM
  have hk₀ : 0 < k := Nat.pos_of_ne_zero hk
  let a₀ : ℝ := 4 * x / 5
  let b : ℝ := x / (20 * (k : ℝ))
  let t : ℂ := (z - (a₀ : ℂ)) / (b : ℂ)
  have hb : 0 < b := by dsimp only [b]; positivity
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hParameters := complex_interpolation_scaled_parameters hk₀ hx hz
  have ht : (k : ℝ) ≤ t.re := by
    have hkCast : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hReal := hParameters.1
    change 3 * (k : ℝ) ≤ t.re at hReal
    linarith only [hReal, hkCast]
  let r (l : Fin k) : ℝ := Real.exp (-(rate l * b))
  let S : Finset ℝ := univ.image r
  have hS : ∀ u ∈ S, 0 < u ∧ u ≤ 1 := by
    intro u hu
    obtain ⟨l, _, rfl⟩ := mem_image.mp hu
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hrate l) hb.le))⟩
  have hCard : S.card ≤ k := card_image_le.trans_eq (card_univ.trans (Fintype.card_fin k))
  obtain ⟨c, hC, hInterpolate⟩ := complex_power_interpolation_coefficients S hS hCard ht hParameters.2
  have hPower (l : Fin k) : (r l : ℂ) ^ t = ∑ j, c j * (r l : ℂ) ^ j.val :=
    hInterpolate (r l) (mem_image.mpr ⟨l, mem_univ _, rfl⟩)
  have hMain (l : Fin k) : Complex.exp (-(rate l : ℂ) * z) =
      Complex.exp (-(rate l : ℂ) * (a₀ : ℂ)) * (r l : ℂ) ^ t := by
    have hR : (r l : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero (-(rate l * b))
    have hLog : Complex.log (r l : ℂ) = ((-(rate l * b) : ℝ) : ℂ) := by
      change Complex.log ((Real.exp (-(rate l * b)) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    rw [Complex.cpow_def_of_ne_zero hR, hLog, ← Complex.exp_add]
    congr 1
    dsimp only [t]
    push_cast
    field_simp [hbC] <;> ring
  have hSample (l : Fin k) (j : Fin k) :
      Complex.exp (-(rate l : ℂ) * ((a₀ + (j.val : ℝ) * b : ℝ) : ℂ)) =
        Complex.exp (-(rate l : ℂ) * (a₀ : ℂ)) * (r l : ℂ) ^ j.val := by
    have hR : (r l : ℂ) = Complex.exp ((-(rate l * b) : ℝ) : ℂ) := Complex.ofReal_exp _
    rw [hR, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEq : complexExponentialSum a rate z =
      ∑ j : Fin k, c j * complexExponentialSum a rate ((a₀ + (j.val : ℝ) * b : ℝ) : ℂ) := by
    unfold complexExponentialSum
    calc
      _ = ∑ l : Fin k, ∑ j : Fin k, c j * (a l * Complex.exp (-(rate l : ℂ) * ((a₀ + (j.val : ℝ) * b : ℝ) : ℂ))) := by
        apply sum_congr rfl
        intro l _
        rw [hMain l, hPower l]
        simp_rw [hSample l]
        rw [mul_sum, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = ∑ j : Fin k, ∑ l : Fin k, c j * (a l * Complex.exp (-(rate l : ℂ) * ((a₀ + (j.val : ℝ) * b : ℝ) : ℂ))) := sum_comm
      _ = _ := by simp only [mul_sum]
  rw [hEq]
  calc
    _ ≤ ∑ j : Fin k, ‖c j‖ * ‖complexExponentialSum a rate ((a₀ + (j.val : ℝ) * b : ℝ) : ℂ)‖ := by
      simpa only [norm_mul] using norm_sum_le (univ : Finset (Fin k))
        (fun j => c j * complexExponentialSum a rate ((a₀ + (j.val : ℝ) * b : ℝ) : ℂ))
    _ ≤ ∑ j : Fin k, ‖c j‖ * M := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hSamples j) (norm_nonneg _))
    _ = (∑ j, ‖c j‖) * M := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hM

end KacFiniteMomentLimitSet
