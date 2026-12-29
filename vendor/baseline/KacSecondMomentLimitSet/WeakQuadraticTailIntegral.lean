import Mathlib

set_option autoImplicit false

open MeasureTheory Filter Set Finset
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem dyadic_cap_bound (x : ℝ) (n : ℕ) :
    min x ((2 : ℝ) ^ n) ≤ 1 + ∑ k ∈ range n, (2 : ℝ) ^ k * (if (2 : ℝ) ^ k < x then 1 else 0) := by
  induction n with
  | zero => simpa using min_le_right x (1 : ℝ)
  | succ n ih =>
    have hPow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hStep : min x ((2 : ℝ) ^ (n + 1)) ≤ min x ((2 : ℝ) ^ n) +
        (2 : ℝ) ^ n * (if (2 : ℝ) ^ n < x then 1 else 0) := by
      by_cases hx : (2 : ℝ) ^ n < x
      · rw [if_pos hx, min_eq_right hx.le, mul_one, pow_succ]
        have hh := min_le_right x ((2 : ℝ) ^ n * 2)
        linarith only [hh]
      · have hx' := le_of_not_gt hx
        rw [if_neg hx, min_eq_left hx', min_eq_left (hx'.trans hPow), mul_zero, add_zero]
    rw [sum_range_succ]
    linarith only [hStep, ih]

theorem integral_le_of_weak_quadratic_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → ℝ} (hA : Measurable A) (hI : Integrable A P) (hNonneg : ∀ ω, 0 ≤ A ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ t > 0, P.real {ω | t < A ω} ≤ C / t ^ 2) :
    (∫ ω, A ω ∂P) ≤ 1 + 2 * C := by
  let E (k : ℕ) := {ω | (2 : ℝ) ^ k < A ω}
  have hE (k : ℕ) : MeasurableSet (E k) := measurableSet_lt measurable_const hA
  have hTermI (k : ℕ) : Integrable (fun ω => (2 : ℝ) ^ k * (E k).indicator (fun _ => (1 : ℝ)) ω) P :=
    ((integrable_const 1).indicator (hE k)).const_mul _
  have hCap (n : ℕ) : (∫ ω, min (A ω) ((2 : ℝ) ^ n) ∂P) ≤ 1 + 2 * C := by
    have hPoint (ω : Ω) : min (A ω) ((2 : ℝ) ^ n) ≤ 1 +
        ∑ k ∈ range n, (2 : ℝ) ^ k * (E k).indicator (fun _ => (1 : ℝ)) ω := by
      simpa only [Set.indicator_apply, Set.mem_setOf_eq, E] using dyadic_cap_bound (A ω) n
    have hAdd := integral_add (integrable_const (1 : ℝ)) (integrable_finset_sum (range n) (fun k _ => hTermI k))
    simp only [Pi.add_apply] at hAdd
    calc
      _ ≤ ∫ ω, 1 + ∑ k ∈ range n, (2 : ℝ) ^ k * (E k).indicator (fun _ => (1 : ℝ)) ω ∂P :=
        integral_mono (hI.inf (integrable_const _)) ((integrable_const 1).add
          (integrable_finset_sum _ (fun k _ => hTermI k))) hPoint
      _ = 1 + ∑ k ∈ range n, (2 : ℝ) ^ k * P.real (E k) := by
        rw [hAdd, integral_finset_sum _ (fun k _ => hTermI k)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        congr 1
        apply sum_congr rfl
        intro k _
        rw [integral_const_mul, integral_indicator_const 1 (hE k), smul_eq_mul, mul_one]
      _ ≤ 1 + ∑ k ∈ range n, C * (1 / (2 : ℝ)) ^ k := by
        apply add_le_add (le_refl (1 : ℝ))
        apply sum_le_sum
        intro k _
        have hh := mul_le_mul_of_nonneg_left (hTail ((2 : ℝ) ^ k) (by positivity))
          (show (0 : ℝ) ≤ 2 ^ k by positivity)
        have heq : (2 : ℝ) ^ k * (C / ((2 : ℝ) ^ k) ^ 2) = C * (1 / (2 : ℝ)) ^ k := by
          rw [one_div_pow]
          field_simp <;> ring
        exact hh.trans_eq heq
      _ ≤ 1 + 2 * C := by
        rw [← mul_sum]
        have hh := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hC
        linarith only [hh]
  have hLim : Tendsto (fun n : ℕ => ∫ ω, min (A ω) ((2 : ℝ) ^ n) ∂P) atTop (𝓝 (∫ ω, A ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => A ω)
      (fun n => (hA.inf measurable_const).aestronglyMeasurable) hI
    · intro n
      exact ae_of_all _ (fun ω => by
        rw [Real.norm_of_nonneg (le_min (hNonneg ω) (by positivity))]
        exact min_le_left _ _)
    · exact ae_of_all _ (fun ω => by
        have hPow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
          (eventually_ge_atTop (A ω))
        apply (tendsto_congr' (show (fun n : ℕ => min (A ω) ((2 : ℝ) ^ n)) =ᶠ[atTop] (fun _ => A ω) from
          hPow.mono (fun n hn => min_eq_left hn))).mpr tendsto_const_nhds)
  exact le_of_tendsto hLim (Eventually.of_forall hCap)

end KacSecondMomentLimitSet
