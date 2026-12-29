import KacFiniteMomentLimitSet.CouplingErrorQuadraticBound
import KacFiniteMomentLimitSet.MomentCouplingScales

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

noncomputable def momentErrorExponent (p : ℝ) : ℝ := (p - 2) / 1024

theorem momentErrorExponent_pos {p : ℝ} (hp : 2 < p) : 0 < momentErrorExponent p := by
  unfold momentErrorExponent
  exact div_pos (sub_pos.mpr hp) (by norm_num)

theorem coupling_rate_le_tailExponent {p : ℝ} (hp : 2 < p) (hp₁ : p < 3) : (p - 2) / 512 ≤ tailExponent p := by
  unfold tailExponent
  apply (le_div_iff₀ (by linarith only [hp] : 0 < p + 2)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hp.le) (show 0 ≤ 512 - (p + 2) by linarith only [hp₁])
  nlinarith only [h]

theorem momentCouplingLength_variance_saving {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p) (hp₁ : p < 3) :
    (momentCouplingLength m p : ℝ) ^ (-((p - 2) / 512)) ≤ (m : ℝ) ^ (-momentErrorExponent p) := by
  have hs : 0 ≤ (p - 2) / 512 := div_nonneg (sub_nonneg.mpr hp.le) (by norm_num)
  have hγ : tailExponent p ≤ 1 := (tailExponent_lt_one_fifth hp hp₁).le.trans (by norm_num)
  have h := momentCouplingLength_negative_power_bound hm p hs
  apply h.trans
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  unfold momentErrorExponent
  have hProd := mul_nonneg hs (sub_nonneg.mpr hγ)
  nlinarith only [hProd]

noncomputable def couplingScalePolynomial (A ρ u : ℝ) : ℝ :=
  10368 * A * u + 2 * Real.exp (2 * ρ) * (10368 * A * u + 10616832 * u ^ 2 + 331776 * Real.exp 1 * u) +
    663552 * Real.exp (2 * ρ) * u ^ 2

theorem moment_coupling_error_square_saving {m : ℕ} (hm : 0 < m) {p A u : ℝ}
    (hp : 2 < p) (hp₁ : p < 3) (hA : 0 ≤ A) (hu : 0 ≤ u) (ρ : ℝ) :
    complexCouplingErrorBound A ((p - 2) / 512) ((m : ℝ) ^ (2 / (p + 2))) u
      (momentCouplingLength m p) (Real.log (m : ℝ) / 2 - ρ) ^ 2 ≤
        couplingScalePolynomial A ρ u * (m : ℝ) ^ (-momentErrorExponent p) := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 ≤ (p - 2) / 512 := div_nonneg (sub_nonneg.mpr hp.le) (by norm_num)
  have hc : 0 ≤ momentErrorExponent p := (momentErrorExponent_pos hp).le
  have hRate := coupling_rate_le_tailExponent hp hp₁
  have hγc : momentErrorExponent p ≤ tailExponent p / 2 := by
    unfold momentErrorExponent
    linarith only [hRate]
  have hExp : Real.exp (-2 * (Real.log (m : ℝ) / 2 - ρ)) = Real.exp (2 * ρ) / m := by
    rw [show -2 * (Real.log (m : ℝ) / 2 - ρ) = 2 * ρ - Real.log (m : ℝ) by ring,
      Real.exp_sub, Real.exp_log hm₀]
  have hD : Real.exp (-2 * (Real.log (m : ℝ) / 2 - ρ)) * (momentCouplingLength m p : ℝ) ≤
      (2 * Real.exp (2 * ρ)) * (m : ℝ) ^ (-momentErrorExponent p) := by
    rw [hExp]
    calc
      _ = Real.exp (2 * ρ) * ((momentCouplingLength m p : ℝ) / m) := by ring
      _ ≤ Real.exp (2 * ρ) * (2 * (m : ℝ) ^ (-tailExponent p / 2)) :=
        mul_le_mul_of_nonneg_left (momentCouplingLength_relative_bound hm hp hp₁) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * ρ) * (2 * (m : ℝ) ^ (-momentErrorExponent p)) := by
        gcongr
        linarith only [hγc]
      _ = _ := by ring
  have hBsq : ((m : ℝ) ^ (2 / (p + 2))) ^ 2 = (m : ℝ) ^ (1 - tailExponent p) := by
    rw [pow_two, ← Real.rpow_add hm₀]
    congr 1
    linarith only [(tailExponent_identities hp).2.1]
  have hB : Real.exp (-2 * (Real.log (m : ℝ) / 2 - ρ)) * ((m : ℝ) ^ (2 / (p + 2))) ^ 2 ≤
      Real.exp (2 * ρ) * (m : ℝ) ^ (-momentErrorExponent p) := by
    rw [hExp, hBsq]
    calc
      _ = Real.exp (2 * ρ) * ((m : ℝ) ^ (1 - tailExponent p) / (m : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = Real.exp (2 * ρ) * (m : ℝ) ^ (-tailExponent p) := by rw [← Real.rpow_sub hm₀]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm₁
        (by linarith only [hγc, tailExponent_pos hp] : -tailExponent p ≤ -momentErrorExponent p)) (Real.exp_pos _).le
  have hBase := complexCouplingErrorBound_square_le hA hs hu (momentCouplingLength_pos hm p)
    (B := (m : ℝ) ^ (2 / (p + 2))) (a := Real.log (m : ℝ) / 2 - ρ)
  have hVar := momentCouplingLength_variance_saving hm hp hp₁
  have hFirst := mul_le_mul_of_nonneg_left hVar (show 0 ≤ 10368 * A * u by positivity)
  have hSecond := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ 10368 * A * u + 10616832 * u ^ 2 + 331776 * Real.exp 1 * u by positivity)
  have hThird := mul_le_mul_of_nonneg_left hB (show 0 ≤ 663552 * u ^ 2 by positivity)
  exact hBase.trans ((add_le_add (add_le_add hFirst hSecond) hThird).trans_eq (by unfold couplingScalePolynomial; ring))

end KacFiniteMomentLimitSet
