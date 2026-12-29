import KacLimitSet2611.ReturnSubsequence

/-! Almost-sure nonzero coefficients from independence and identical distribution.
This module proves a probability statement, but does not prove recurrence of Lindley paths. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace KacLimitSet2611

theorem measure_nonzero_ne_zero_of_integral_sq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hsecond : (∫ ω, (X ω) ^ 2 ∂μ) = 1) :
    μ {ω | X ω ≠ 0} ≠ 0 := by
  intro hzero
  have hae : ∀ᵐ ω ∂μ, X ω = 0 := by
    rw [ae_iff]
    exact hzero
  have hint : (∫ ω, (X ω) ^ 2 ∂μ) = 0 := by
    calc
      _ = ∫ _ω, (0 : ℝ) ∂μ := integral_congr_ae (hae.mono (fun ω hω => by simp [hω]))
      _ = 0 := integral_zero _ _
  linarith

/-- Independent identically distributed coefficients with positive nonzero probability
are nonzero infinitely often, on a single probability-one event. -/
theorem ae_frequently_nonzero_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hpos : μ {ω | ξ 0 ω ≠ 0} ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ξ n ω ≠ 0 := by
  let s : ℕ → Set Ω := fun n => ξ n ⁻¹' ({0} : Set ℝ)ᶜ
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (hmeas n) (measurableSet_singleton 0).compl
  have hi : iIndepSet s μ := by
    apply (iIndepSet_iff_meas_biInter hs).mpr
    intro S
    exact hindep.measure_inter_preimage_eq_mul S (sets := fun _ => ({0} : Set ℝ)ᶜ)
      (fun _ _ => (measurableSet_singleton 0).compl)
  have hp (n : ℕ) : μ (s n) = μ (s 0) :=
    (hident n).measure_mem_eq (measurableSet_singleton 0).compl
  have hsum : (∑' n, μ (s n)) = ∞ := by
    simp_rw [hp]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hfull := measure_limsup_eq_one hs hi hsum
  have hae : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).mpr hfull
  filter_upwards [hae] with ω hω
  simpa only [s, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using
    (mem_limsup_iff_frequently_mem.mp hω)

theorem ae_exists_nonzero_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hpos : μ {ω | ξ 0 ω ≠ 0} ≠ 0) : ∀ᵐ ω ∂μ, ∃ j, ξ j ω ≠ 0 :=
  (ae_frequently_nonzero_of_iid hmeas hindep hident hpos).mono (fun _ h => h.exists)

theorem ae_first_nonzero_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hpos : μ {ω | ξ 0 ω ≠ 0} ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ j, ξ j ω ≠ 0 ∧ ∀ k < j, ξ k ω = 0 := by
  classical
  filter_upwards [ae_exists_nonzero_of_iid hmeas hindep hident hpos] with ω hω
  exact ⟨Nat.find hω, Nat.find_spec hω, fun k hk => not_not.mp (Nat.find_min hω hk)⟩

theorem ae_eventually_kacPolynomial_ne_zero_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hsecond : (∫ ω, (ξ 0 ω) ^ 2 ∂μ) = 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, kacPolynomial (fun j => ξ j ω) n ≠ 0 := by
  filter_upwards [ae_exists_nonzero_of_iid hmeas hindep hident
    (measure_nonzero_ne_zero_of_integral_sq_eq_one hsecond)] with ω hω
  exact eventually_kacPolynomial_ne_zero hω

end KacLimitSet2611
