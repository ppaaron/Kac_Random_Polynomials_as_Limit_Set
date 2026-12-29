import KacFiniteMomentLimitSet.DyadicLocalFilters

set_option autoImplicit false

open Filter Finset
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem tendsto_log_exp_one_add_div_atTop :
    Tendsto (fun H : ℝ => Real.log (Real.exp 1 + H) / H) atTop (𝓝 0) := by
  have hShift : Tendsto (fun H : ℝ => H + Real.exp 1) atTop atTop :=
    tendsto_atTop_mono (fun H => le_add_of_nonneg_right (Real.exp_pos (1 : ℝ)).le) tendsto_id
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-Real.exp 1) 1 one_ne_zero).comp hShift
  simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right, add_comm] using h

theorem eventually_inadmissible_filter_threshold_budget
    {a ε₀ B η : ℝ} (ha : 0 < a) (hε₀ : 0 < ε₀) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ H : ℝ in atTop, 2 ≤ H ∧ ∀ T : ℝ, 0 ≤ T →
      ∀ (J : Finset ℕ) (ℓ : ℕ → ℝ) (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ),
        (∀ i ∈ J, 0 ≤ ℓ i) → (∀ r ∈ F, H ≤ h r) → (∑ i ∈ J, ℓ i) ≤ B * T →
        (∑ r ∈ F.filter (fun r => ε₀ * h r <
          ((dyadicLocalFilterSet J ℓ h a r).card : ℝ) * Real.log (Real.exp 1 + h r)), h r) ≤ η * T := by
  let K := (localFilterCostConstant a / ε₀) * B
  have hLimit := tendsto_log_exp_one_add_div_atTop.const_mul K
  have hSmall : ∀ᶠ H : ℝ in atTop, K * (Real.log (Real.exp 1 + H) / H) ≤ η := by
    simpa only [mul_zero] using hLimit.eventually (eventually_le_nhds (by simpa only [mul_zero] using hη))
  filter_upwards [hSmall, eventually_ge_atTop (2 : ℝ)] with H hSmall hH
  refine ⟨hH, ?_⟩
  intro T hT J ℓ F h hℓ hMin hBudget
  have hCoefficient : 0 ≤ (localFilterCostConstant a / ε₀) * Real.log (Real.exp 1 + H) / H := by
    have hConst := localFilterCostConstant_pos ha
    have hLog : 0 ≤ Real.log (Real.exp 1 + H) := Real.log_nonneg
      (by linarith only [hH, Real.exp_pos (1 : ℝ)])
    positivity
  calc
    _ ≤ (localFilterCostConstant a / ε₀) * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) :=
      inadmissible_dyadic_filter_threshold_sum J ℓ F h ha hH hε₀ hℓ hMin
    _ ≤ (localFilterCostConstant a / ε₀) * Real.log (Real.exp 1 + H) / H * (B * T) :=
      mul_le_mul_of_nonneg_left hBudget hCoefficient
    _ = (K * (Real.log (Real.exp 1 + H) / H)) * T := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hT

end KacFiniteMomentLimitSet
