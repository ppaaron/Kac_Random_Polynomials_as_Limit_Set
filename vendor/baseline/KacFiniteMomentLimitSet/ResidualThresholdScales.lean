import KacFiniteMomentLimitSet.AnalyticResidualRow
import KacFiniteMomentLimitSet.PowerScaleErrors

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def residualScaleConstant (ν : Measure ℝ) (p ρ : ℝ) : ℝ :=
  2048 * Real.exp 1 * (∫ x : ℝ, |x| ^ p ∂ν) + 8388608 * Real.exp (2 * tailExponent p * ρ)

theorem residualScaleConstant_nonneg (ν : Measure ℝ) (p ρ : ℝ) :
    0 ≤ residualScaleConstant ν p ρ := by
  have hM : 0 ≤ ∫ x : ℝ, |x| ^ p ∂ν := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  unfold residualScaleConstant
  positivity

theorem residualRowThreshold_square_saving {ν : Measure ℝ} {m : ℕ} (hm : 0 < m)
    {p u : ℝ} (hp : 2 < p) (hu : 1 ≤ u) (ρ : ℝ) :
    residualRowThreshold ν p ((m : ℝ) ^ (2 / (p + 2))) (Real.log (m : ℝ) / 2 - ρ) u ^ 2 ≤
      residualScaleConstant ν p ρ * (m : ℝ) ^ (-tailExponent p) * u ^ 2 := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hγ := tailExponent_pos hp
  have hM : 0 ≤ ∫ x : ℝ, |x| ^ p ∂ν := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hBpow : ((m : ℝ) ^ (2 / (p + 2))) ^ (2 - p) = (m : ℝ) ^ (-(2 * tailExponent p)) := by
    rw [← Real.rpow_mul hm₀.le]
    congr 1
    unfold tailExponent
    field_simp
    ring
  have hExpSq : Real.exp (-tailExponent p * (Real.log (m : ℝ) / 2 - ρ)) ^ 2 =
      Real.exp (2 * tailExponent p * ρ) * (m : ℝ) ^ (-tailExponent p) := by
    rw [pow_two, ← Real.exp_add, Real.rpow_def_of_pos hm₀, ← Real.exp_add]
    congr 1
    ring
  have hPower : (m : ℝ) ^ (-(2 * tailExponent p)) ≤ (m : ℝ) ^ (-tailExponent p) :=
    Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith only [hγ])
  have hU : u ≤ u ^ 2 := by nlinarith only [hu]
  have hRoot := Real.sq_sqrt (show 0 ≤
    (Real.exp 1 * (4 * ((m : ℝ) ^ (2 / (p + 2))) ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν))) * 16 * u by
      have hu₀ := zero_le_one.trans hu
      positivity)
  have hElementary := sq_nonneg (Real.sqrt
    ((Real.exp 1 * (4 * ((m : ℝ) ^ (2 / (p + 2))) ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν))) * 16 * u) -
      512 * Real.exp (-tailExponent p * (Real.log (m : ℝ) / 2 - ρ)) * u)
  have hFirst := mul_le_mul hPower hU (zero_le_one.trans hu)
    (Real.rpow_nonneg hm₀.le (-tailExponent p))
  have hFirst' := mul_le_mul_of_nonneg_left hFirst
    (show 0 ≤ 2048 * Real.exp 1 * (∫ x : ℝ, |x| ^ p ∂ν) by positivity)
  unfold residualRowThreshold residualScaleConstant
  rw [hBpow]
  rw [hBpow] at hRoot hElementary
  have hExpSq' := congrArg (fun x : ℝ => 8388608 * x * u ^ 2) hExpSq
  nlinarith only [hRoot, hElementary, hExpSq', hFirst']

theorem sparseBlockScale_uniform_residual_tolerance (ν : Measure ℝ) {p κ L : ℝ}
    (hp : 2 < p) (hκ : 0 < κ) (hκ₁ : κ < 1) (hL : 0 ≤ L) (ρ D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      residualRowThreshold ν p ((sparseBlockScale T q : ℝ) ^ (2 / (p + 2)))
        (Real.log (sparseBlockScale T q : ℝ) / 2 - ρ) (Real.exp (L * T ^ κ)) ≤ Real.exp (-D * T ^ κ) := by
  have hSmall := sparseBlockScale_uniform_stretched_error hκ hκ₁ (tailExponent_pos hp) 0 (2 * L + 2 * D + 1)
  have hConst := (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hκ)).eventually
    (eventually_ge_atTop (residualScaleConstant ν p ρ))
  filter_upwards [hSmall, hConst, eventually_ge_atTop (1 : ℝ)] with T hSmall hConst hT
  intro q hq hqSmall
  have hU : 1 ≤ Real.exp (L * T ^ κ) := Real.one_le_exp (mul_nonneg hL (Real.rpow_nonneg (zero_le_one.trans hT) _))
  have hSq := residualRowThreshold_square_saving (ν := ν) (sparseBlockScale_pos T q) hp hU ρ
  have hSaving : (sparseBlockScale T q : ℝ) ^ (-tailExponent p) ≤ Real.exp (-(2 * L + 2 * D + 1) * T ^ κ) := by
    simpa only [Real.rpow_zero, one_mul] using hSmall q hq hqSmall
  have hMajor : residualScaleConstant ν p ρ * (sparseBlockScale T q : ℝ) ^ (-tailExponent p) *
      Real.exp (L * T ^ κ) ^ 2 ≤ Real.exp (-D * T ^ κ) ^ 2 := by
    calc
      _ ≤ (Real.exp (T ^ κ) * Real.exp (-(2 * L + 2 * D + 1) * T ^ κ)) *
          Real.exp (L * T ^ κ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hConst hSaving (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.exp_pos _).le) (sq_nonneg _)
      _ = _ := by
        simp only [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hPos := Real.exp_pos (-D * T ^ κ)
  nlinarith only [hSq.trans hMajor, hPos]

end KacFiniteMomentLimitSet
