import Mathlib

/-! Chernoff, summability and Borel--Cantelli for logarithmic upper envelopes.
No independence between the random variables of different degrees is required.
The cumulant bound is an explicit analytic hypothesis, not an asserted input. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KacLimitSet2611

/-- A summable majorant for the real probabilities gives the first Borel--Cantelli conclusion. -/
theorem ae_eventually_notMem_of_summable_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hs : Summable (fun n => μ.real (E n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E n := by
  apply ae_eventually_notMem
  have he : (fun n => ENNReal.ofReal (μ.real (E n))) = (fun n => μ (E n)) :=
    funext (fun n => ofReal_measureReal (measure_ne_top μ (E n)))
  simpa only [he] using hs.tsum_ofReal_ne_top

/-- A cumulant bound with exponent strictly better than one makes all upper tails summable. -/
theorem summable_tail_of_cgf_log_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {a s p C : ℝ} (hs : 0 ≤ s) (hgap : 1 < a * s - p)
    (hint : ∀ᶠ n in atTop, Integrable (fun ω => Real.exp (s * X n ω)) μ)
    (hcgf : ∀ᶠ n in atTop, cgf (X n) μ s ≤ p * Real.log n + C) :
    Summable (fun n : ℕ => μ.real {ω | a * Real.log n ≤ X n ω}) := by
  have hsum : Summable (fun n : ℕ => Real.exp C * (n : ℝ) ^ (-(a*s-p))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  apply hsum.of_norm_bounded_eventually_nat
  filter_upwards [hint, hcgf, eventually_ge_atTop 1] with n hi hc hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  calc
    μ.real {ω | a * Real.log n ≤ X n ω}
        ≤ Real.exp (-s * (a * Real.log n) + cgf (X n) μ s) :=
      measure_ge_le_exp_cgf _ hs hi
    _ ≤ Real.exp (C + Real.log n * (-(a*s-p))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = Real.exp C * (n : ℝ) ^ (-(a*s-p)) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hnpos]

/-- The previous summability result gives an almost-sure eventual normalized upper bound. -/
theorem ae_eventually_lt_of_cgf_log_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {a s p C : ℝ} (hs : 0 ≤ s) (hgap : 1 < a * s - p)
    (hint : ∀ᶠ n in atTop, Integrable (fun ω => Real.exp (s * X n ω)) μ)
    (hcgf : ∀ᶠ n in atTop, cgf (X n) μ s ≤ p * Real.log n + C) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω / Real.log n < a := by
  have hb := ae_eventually_notMem_of_summable_measureReal
    (summable_tail_of_cgf_log_bound hs hgap hint hcgf)
  filter_upwards [hb] with ω hω
  filter_upwards [hω, eventually_ge_atTop 2] with n hn htwo
  apply (div_lt_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).mpr
  simpa only [Set.mem_setOf_eq, not_le] using hn

/-- A countable family of upper envelopes yields a limsup bound. Nonnegativity
supplies the coboundedness required for the real-valued limsup. -/
theorem ae_limsup_le_of_countable_envelopes
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : ℕ → Ω → ℝ} {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c))
    (hlo : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 ≤ x n ω)
    (hupper : ∀ k, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, x n ω ≤ a k) :
    ∀ᵐ ω ∂μ, limsup (fun n => x n ω) atTop ≤ c := by
  filter_upwards [hlo, ae_all_iff.mpr hupper] with ω hω hu
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => x n ω) := ⟨0, hω⟩
  exact ge_of_tendsto ha (Filter.Eventually.of_forall
    (fun k => limsup_le_of_le hb.isCoboundedUnder_le (hu k)))

/-- All analytic work is exposed as a family of cumulant estimates with a strict
Chernoff gap. There is no iid hypothesis on the degree-indexed counts. -/
theorem ae_limsup_le_of_cgf_log_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c))
    (hlo : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 ≤ X n ω / Real.log n)
    (hbound : ∀ k, ∃ s p C : ℝ, 0 ≤ s ∧ 1 < a k * s - p ∧
      (∀ᶠ n in atTop, Integrable (fun ω => Real.exp (s * X n ω)) μ) ∧
      (∀ᶠ n in atTop, cgf (X n) μ s ≤ p * Real.log n + C)) :
    ∀ᵐ ω ∂μ, limsup (fun n => X n ω / Real.log n) atTop ≤ c := by
  apply ae_limsup_le_of_countable_envelopes ha hlo
  intro k
  obtain ⟨s, p, C, hs, hgap, hi, hc⟩ := hbound k
  filter_upwards [ae_eventually_lt_of_cgf_log_bound hs hgap hi hc] with ω hω
  exact hω.mono (fun _ hn => hn.le)

end KacLimitSet2611
