import KacLimitSet2611.ChernoffUpper
import KacLimitSet2611.PressureKernel

/-! The pressure-to-upper-envelope implication for the concrete Kac pressure.
The extended nonnegative Legendre transform avoids the arbitrary default of
real sSup on an unbounded set. Finiteness and the critical root are not assumed
by this definition and must be proved separately. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KacLimitSet2611

noncomputable def kacUpperRate (a : ℝ) : ℝ≥0∞ :=
  ⨆ θ : ℝ, ⨆ (_ : 0 ≤ θ), ENNReal.ofReal (a*θ-kacPressure θ)

theorem one_lt_kacUpperRate_iff (a : ℝ) :
    1 < kacUpperRate a ↔ ∃ θ : ℝ, 0 ≤ θ ∧ 1 < a*θ-kacPressure θ := by
  simp only [kacUpperRate, lt_iSup_iff, ENNReal.one_lt_ofReal, exists_prop]

theorem kacUpperRate_mono : Monotone kacUpperRate := by
  intro a b hab
  apply iSup_le
  intro θ
  apply iSup_le
  intro hθ
  exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans
    (le_iSup_of_le θ (le_iSup_of_le hθ le_rfl))

theorem positive_tilt_of_one_lt_kacUpperRate {a : ℝ} (h : 1 < kacUpperRate a) :
    ∃ θ : ℝ, 0 < θ ∧ 1 < a*θ-kacPressure θ := by
  obtain ⟨θ, hθ, hg⟩ := (one_lt_kacUpperRate_iff a).mp h
  refine ⟨θ, lt_of_le_of_ne hθ ?_, hg⟩
  intro hzero
  subst θ
  norm_num [kacPressure_zero] at hg

/-- The strict gap absorbs every o(log n) error in the cumulant asymptotic. -/
theorem cgf_log_bound_of_normalized_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {a θ p : ℝ} (hgap : 1 < a*θ-p)
    (hlim : Tendsto (fun n : ℕ => cgf (X n) μ θ / Real.log n) atTop (𝓝 p)) :
    ∃ q : ℝ, 1 < a*θ-q ∧
      (∀ᶠ n : ℕ in atTop, cgf (X n) μ θ ≤ q*Real.log n) := by
  let q := (p + (a*θ-1))/2
  have hpq : p < q := by dsimp [q]; linarith
  refine ⟨q, by dsimp [q]; linarith, ?_⟩
  filter_upwards [hlim.eventually (eventually_lt_nhds hpq), eventually_ge_atTop 2]
    with n hn htwo
  exact ((div_lt_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).mp hn).le

/-- At any level whose Legendre rate exceeds one, the normalized count is
almost surely eventually strictly below that level. -/
theorem ae_eventually_lt_of_pressure_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {a : ℝ} (hrate : 1 < kacUpperRate a)
    (hint : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ n in atTop,
      Integrable (fun ω => Real.exp (θ*X n ω)) μ)
    (hlim : ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun n : ℕ => cgf (X n) μ θ / Real.log n) atTop (𝓝 (kacPressure θ))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω / Real.log n < a := by
  obtain ⟨θ, hθ, hg⟩ := positive_tilt_of_one_lt_kacUpperRate hrate
  obtain ⟨q, hq, hb⟩ := cgf_log_bound_of_normalized_tendsto hg (hlim θ hθ.le)
  apply ae_eventually_lt_of_cgf_log_bound (C := 0) hθ.le hq (hint θ hθ.le)
  simpa only [add_zero] using hb

/-- A rigorous upper endpoint criterion; it does not claim that the critical
constant or the pressure asymptotic has already been established. -/
theorem ae_limsup_le_of_pressure_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ}
    (hcritical : ∀ a : ℝ, c < a → 1 < kacUpperRate a)
    (hnonneg : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 ≤ X n ω / Real.log n)
    (hint : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ n in atTop,
      Integrable (fun ω => Real.exp (θ*X n ω)) μ)
    (hlim : ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun n : ℕ => cgf (X n) μ θ / Real.log n) atTop (𝓝 (kacPressure θ))) :
    ∀ᵐ ω ∂μ, limsup (fun n => X n ω / Real.log n) atTop ≤ c := by
  apply ae_limsup_le_of_countable_envelopes
    (a := fun k => c + 1 / ((k : ℝ)+1))
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add c) hnonneg
  intro k
  have hk : c < c + 1/((k : ℝ)+1) := lt_add_of_pos_right c (by positivity)
  filter_upwards [ae_eventually_lt_of_pressure_limit (hcritical _ hk) hint hlim] with ω hω
  exact hω.mono (fun _ hn => hn.le)

end KacLimitSet2611
