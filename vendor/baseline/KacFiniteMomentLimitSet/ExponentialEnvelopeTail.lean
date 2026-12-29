import KacFiniteMomentLimitSet.ComplexGridBudget
import Mathlib.Probability.Moments.MGFAnalytic

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_exponential_envelope_family_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β G M : ℝ}
    (hβ : 0 < β) (hG : 0 < G) (hM : 0 < M) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) → ∀ f : Fin N → Ω → ℝ,
      (∀ i, Integrable (fun sample => Real.exp (f i sample / 4)) μ ∧
        (∫ sample, Real.exp (f i sample / 4) ∂μ) ≤ M) →
      μ.real {sample | ∃ i : Fin N, Real.exp (T ^ β) < f i sample} ≤ Real.exp (-D * T) := by
  have hGrowth := eventually_stretched_exp_linear_lower hβ (by norm_num : (0 : ℝ) < 1) (4 * (|D| + 2))
  have hPrefactor := eventually_stretched_exp_linear_lower (κ := 1) (L := 1)
    (by norm_num) (by norm_num) (2 * G * M)
  simp only [one_mul, Real.rpow_one] at hGrowth hPrefactor
  filter_upwards [hGrowth, hPrefactor, eventually_ge_atTop (1 : ℝ)] with T hGrowth hPrefactor hT
  intro N hN f hMoment
  let E (i : Fin N) : Set Ω := {sample | Real.exp (T ^ β) < f i sample}
  have hOne (i : Fin N) : μ.real (E i) ≤ Real.exp (-(Real.exp (T ^ β)) / 4) * M := by
    have hInt : Integrable (fun sample => Real.exp ((1 / 4 : ℝ) * f i sample)) μ := by
      simpa only [div_eq_mul_inv, one_div, mul_comm, one_mul] using (hMoment i).1
    have hMGF : mgf (f i) μ (1 / 4 : ℝ) ≤ M := by
      simpa only [mgf, div_eq_mul_inv, one_div, mul_comm, one_mul] using (hMoment i).2
    have h := measure_ge_le_exp_mul_mgf (X := f i) (Real.exp (T ^ β)) (by norm_num : (0 : ℝ) ≤ 1 / 4) hInt
    have hSub : E i ⊆ {sample | Real.exp (T ^ β) ≤ f i sample} := by
      intro sample hsample
      exact (show Real.exp (T ^ β) < f i sample from hsample).le
    calc
      _ ≤ μ.real {sample | Real.exp (T ^ β) ≤ f i sample} := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)
      _ ≤ _ := h
      _ ≤ _ := by
        rw [show -(1 / 4 : ℝ) * Real.exp (T ^ β) = -Real.exp (T ^ β) / 4 by ring]
        exact mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le
  have hNM : (N : ℝ) * M ≤ Real.exp T := by
    have hScale := mul_le_mul_of_nonneg_left (by linarith only [hT] : 1 + T ≤ 2 * T) hG.le
    have h := mul_le_mul_of_nonneg_right (hN.trans hScale) hM.le
    exact h.trans (by nlinarith only [hPrefactor])
  have hEvent : {sample | ∃ i : Fin N, Real.exp (T ^ β) < f i sample} = ⋃ i, E i := by
    ext sample
    simp only [E, mem_setOf_eq, mem_iUnion]
  rw [hEvent]
  calc
    _ ≤ ∑ i : Fin N, μ.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : Fin N, Real.exp (-Real.exp (T ^ β) / 4) * M := sum_le_sum (fun i _ => hOne i)
    _ = ((N : ℝ) * M) * Real.exp (-Real.exp (T ^ β) / 4) := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ Real.exp T * Real.exp (-Real.exp (T ^ β) / 4) := mul_le_mul_of_nonneg_right hNM (Real.exp_pos _).le
    _ = Real.exp (T - Real.exp (T ^ β) / 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hGrowth, hT, mul_le_mul_of_nonneg_right (le_abs_self D) (zero_le_one.trans hT)])

end KacFiniteMomentLimitSet
