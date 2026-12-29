import Mathlib

/-! The constant-magnitude coefficient-law branch in Section 4.1.
Centering and the second moment are used to derive the symmetric two-point law. -/

open MeasureTheory ProbabilityTheory Filter

namespace KacLimitSet2611

theorem ae_abs_eq_one_of_constant_magnitude {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hsecond : (∫ ω, (X ω) ^ 2 ∂μ) = 1)
    (hmag : ∃ r : ℝ, ∀ᵐ ω ∂μ, |X ω| = r) : ∀ᵐ ω ∂μ, |X ω| = 1 := by
  obtain ⟨r, hr⟩ := hmag
  obtain ⟨ω, hω⟩ := hr.exists
  have hr0 : 0 ≤ r := hω ▸ abs_nonneg (X ω)
  have hi : (∫ ω, (X ω) ^ 2 ∂μ) = r ^ 2 := by
    calc
      _ = ∫ _ω, r ^ 2 ∂μ := integral_congr_ae (hr.mono (fun ω hω => by rw [← hω, sq_abs]))
      _ = r ^ 2 := by simp
  have hprod : (r - 1) * (r + 1) = 0 := by nlinarith
  have hr1 : r = 1 := by
    rcases mul_eq_zero.mp hprod with h | h <;> linarith
  simpa only [hr1] using hr

theorem ae_two_point_of_abs_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (habs : ∀ᵐ ω ∂μ, |X ω| = 1) :
    ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1 := by
  filter_upwards [habs] with ω hω
  rcases le_total (X ω) 0 with h | h
  · right
    rw [abs_of_nonpos h] at hω
    linarith
  · left
    rwa [abs_of_nonneg h] at hω

/-- Mean zero fixes both masses of an almost-sure {-1,1}-valued variable. -/
theorem half_masses_of_centered_two_point {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hmean : (∫ ω, X ω ∂μ) = 0)
    (hpm : ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1) :
    μ.real {ω | X ω = 1} = 1 / 2 ∧ μ.real {ω | X ω = -1} = 1 / 2 := by
  classical
  let S : Set Ω := {ω | X ω = 1}
  have hS : MeasurableSet S := hX (measurableSet_singleton 1)
  have hi : Integrable (S.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hrep : X =ᵐ[μ] fun ω => 2 * S.indicator (fun _ : Ω => (1 : ℝ)) ω - 1 := by
    filter_upwards [hpm] with ω hω
    rcases hω with h | h <;> norm_num [S, Set.indicator_apply, Set.mem_setOf_eq, h]
  have hint : (∫ ω, X ω ∂μ) = 2 * μ.real S - 1 := by
    calc
      _ = ∫ ω, (2 * S.indicator (fun _ : Ω => (1 : ℝ)) ω - 1) ∂μ := integral_congr_ae hrep
      _ = 2 * μ.real S - 1 := by
        rw [integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
          integral_indicator_const 1 hS]
        simp
  have hp : μ.real S = 1 / 2 := by linarith
  have hevents : {ω | X ω = -1} =ᵐ[μ] Sᶜ := by
    apply eventuallyEq_set.mpr
    filter_upwards [hpm] with ω hω
    change (X ω = -1) ↔ ¬ (X ω = 1)
    rcases hω with h | h <;> norm_num [h]
  have htotal := measureReal_add_measureReal_compl (μ := μ) hS
  have hn : μ.real {ω | X ω = -1} = 1 / 2 := by
    rw [measureReal_congr hevents]
    simpa only [probReal_univ] using (show μ.real Sᶜ = 1 / 2 by
      rw [probReal_univ] at htotal
      linarith)
  exact ⟨hp, hn⟩

theorem symmetric_sign_law_of_constant_magnitude {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hmean : (∫ ω, X ω ∂μ) = 0)
    (hsecond : (∫ ω, (X ω) ^ 2 ∂μ) = 1)
    (hmag : ∃ r : ℝ, ∀ᵐ ω ∂μ, |X ω| = r) :
    (∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1) ∧
      μ.real {ω | X ω = 1} = 1 / 2 ∧ μ.real {ω | X ω = -1} = 1 / 2 := by
  have hpm := ae_two_point_of_abs_eq_one (ae_abs_eq_one_of_constant_magnitude hsecond hmag)
  exact ⟨hpm, half_masses_of_centered_two_point hX hmean hpm⟩

end KacLimitSet2611
