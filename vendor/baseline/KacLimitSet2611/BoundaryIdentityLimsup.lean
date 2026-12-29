import KacLimitSet2611.BoundaryIdentityUpper
import KacLimitSet2611.PressureCritical

/-! A conditional upper endpoint for logarithmically sampled process counts.
The exact squared moment-generating identity and exponential integrability
remain explicit inputs. No identity for actual Gaussian zeros is asserted. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_cgf_log_bound_of_boundary_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (θ ε : ℝ) (hε : 0 < ε)
    (hint : ∀ᶠ L in atTop, Integrable (fun ω => Real.exp (θ*X L ω)) μ)
    (hid : ∀ᶠ L in atTop, (mgf (X L) μ θ)^2 =
      whFredholmKernelSeries L (Real.exp (2*θ)-1) *
        whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᶠ n : ℕ in atTop,
      cgf (X (Real.log n)) μ θ ≤ (kacPressure θ+ε)*Real.log n := by
  have hu := tendsto_log_nat_atTop.eventually
    (eventually_cgf_upper_of_boundary_identity X θ hint hid ε hε)
  filter_upwards [hu,eventually_ge_atTop 2] with n hn hn2
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact ((div_lt_iff₀ hlog).mp hn).le

theorem ae_eventually_lt_of_boundary_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) {a : ℝ} (hrate : 1 < kacUpperRate a)
    (hint : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ L in atTop,
      Integrable (fun ω => Real.exp (θ*X L ω)) μ)
    (hid : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ L in atTop, (mgf (X L) μ θ)^2 =
      whFredholmKernelSeries L (Real.exp (2*θ)-1) *
        whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, X (Real.log n) ω/Real.log n < a := by
  obtain ⟨θ,hθ,hgap⟩ := positive_tilt_of_one_lt_kacUpperRate hrate
  let ε := (a*θ-kacPressure θ-1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hg : 1 < a*θ-(kacPressure θ+ε) := by dsimp [ε]; linarith
  apply ae_eventually_lt_of_cgf_log_bound (C := 0) hθ.le hg
    (tendsto_log_nat_atTop.eventually (hint θ hθ.le))
  simpa only [add_zero] using
    eventually_cgf_log_bound_of_boundary_identity X θ ε hε (hint θ hθ.le) (hid θ hθ.le)

theorem ae_limsup_le_critical_of_boundary_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ)
    (hnonneg : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, 0 ≤ X (Real.log n) ω/Real.log n)
    (hint : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ L in atTop,
      Integrable (fun ω => Real.exp (θ*X L ω)) μ)
    (hid : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ L in atTop, (mgf (X L) μ θ)^2 =
      whFredholmKernelSeries L (Real.exp (2*θ)-1) *
        whBoundaryFactor L (Real.exp θ) (Real.exp_pos θ)) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ => X (Real.log n) ω/Real.log n) atTop ≤ kacCriticalLevel := by
  apply ae_limsup_le_of_countable_envelopes
    (a := fun k => kacCriticalLevel+1/((k:ℝ)+1))
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add kacCriticalLevel) hnonneg
  intro k
  have hk : kacCriticalLevel < kacCriticalLevel+1/((k:ℝ)+1) :=
    lt_add_of_pos_right _ (by positivity)
  filter_upwards [ae_eventually_lt_of_boundary_identity X
    (one_lt_kacUpperRate_of_critical_lt hk) hint hid] with ω hω
  exact hω.mono (fun _ hn => hn.le)

end KacLimitSet2611
