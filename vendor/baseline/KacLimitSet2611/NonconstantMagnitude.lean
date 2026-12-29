import Mathlib

/-! The positive-quadrant sign choice for nonconstant coefficient magnitudes.
The argument uses exchangeability, independence, and a genuine finite-second-moment proof. -/

open MeasureTheory ProbabilityTheory Filter

namespace KacLimitSet2611

theorem memLp_two_of_second_moment_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Measurable X)
    (hsecond : (∫ ω, (X ω) ^ 2 ∂μ) = 1) : MemLp X 2 μ := by
  apply (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr
  exact Integrable.of_integral_ne_zero (by rw [hsecond]; norm_num)

/-- Two independent L2 variables that agree almost everywhere must be constant. -/
theorem ae_constant_of_independent_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hind : IndepFun X Y μ)
    (heq : X =ᵐ[μ] Y) : ∃ r : ℝ, ∀ᵐ ω ∂μ, X ω = r := by
  have hint : (∫ ω, X ω ∂μ) = ∫ ω, Y ω ∂μ := integral_congr_ae heq
  have hmul : (∫ ω, X ω * Y ω ∂μ) = ∫ ω, (X ω) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [heq] with ω hω
    rw [← hω, pow_two]
  have hcov := hind.covariance_eq_zero hX hY
  rw [covariance_eq_sub hX hY] at hcov
  change (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) = 0 at hcov
  rw [hmul, ← hint] at hcov
  have hv : variance X μ = 0 := by
    rw [variance_eq_sub hX]
    simpa only [Pi.pow_apply, pow_two] using hcov
  exact ⟨∫ ω, X ω ∂μ, ae_eq_integral_of_variance_eq_zero hX hv⟩

theorem measure_abs_gt_pos_of_nonconstant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hind : IndepFun X Y μ)
    (hident : IdentDistrib X Y μ μ)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |X ω| = r) :
    0 < μ {ω | |Y ω| < |X ω|} := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hswap := hident.prodMk hident.symm hind hind.symm
  have hprob : μ {ω | |Y ω| < |X ω|} = μ {ω | |X ω| < |Y ω|} := by
    simpa only [Set.preimage_setOf_eq] using hswap.measure_mem_eq
      (show MeasurableSet {p : ℝ × ℝ | |p.2| < |p.1|} from
        measurableSet_lt measurable_snd.abs measurable_fst.abs)
  have hz' : μ {ω | |X ω| < |Y ω|} = 0 := by rw [← hprob, hz]
  have hle : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω| := by
    rw [ae_iff]
    simpa only [not_le] using hz
  have hge : ∀ᵐ ω ∂μ, |Y ω| ≤ |X ω| := by
    rw [ae_iff]
    simpa only [not_le] using hz'
  have heq : (fun ω => |X ω|) =ᵐ[μ] (fun ω => |Y ω|) := by
    filter_upwards [hle, hge] with ω h1 h2
    exact le_antisymm h1 h2
  exact hnonconst (ae_constant_of_independent_ae_eq hX.abs hY.abs
    (hind.comp measurable_abs measurable_abs) heq)

theorem exists_sign_of_abs_gt_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hpos : 0 < μ {ω | |Y ω| < |X ω|}) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ 0 < μ {ω | σ * X ω < -|Y ω|} := by
  have hsubset : {ω | |Y ω| < |X ω|} ⊆
      {ω | X ω < -|Y ω|} ∪ {ω | -X ω < -|Y ω|} := by
    intro ω hω
    change |Y ω| < |X ω| at hω
    rcases lt_abs.mp hω with h | h
    · right
      change -X ω < -|Y ω|
      linarith
    · left
      change X ω < -|Y ω|
      linarith
  by_cases hleft : μ {ω | X ω < -|Y ω|} = 0
  · have hright : μ {ω | -X ω < -|Y ω|} ≠ 0 := by
      intro hz
      exact hpos.ne' (measure_mono_null hsubset (measure_union_null hleft hz))
    refine ⟨-1, Or.inl rfl, ?_⟩
    simpa only [neg_one_mul] using pos_iff_ne_zero.mpr hright
  · refine ⟨1, Or.inr rfl, ?_⟩
    simpa only [one_mul] using pos_iff_ne_zero.mpr hleft

theorem exists_sign_of_nonconstant_magnitude {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hind : IndepFun X Y μ)
    (hident : IdentDistrib X Y μ μ)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |X ω| = r) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ 0 < μ {ω | σ * X ω < -|Y ω|} :=
  exists_sign_of_abs_gt_pos (measure_abs_gt_pos_of_nonconstant hX hY hind hident hnonconst)

theorem exists_sign_of_nonconstant_unit_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hind : IndepFun X Y μ) (hident : IdentDistrib X Y μ μ)
    (hsecond : (∫ ω, (X ω) ^ 2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |X ω| = r) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ 0 < μ {ω | σ * X ω < -|Y ω|} := by
  have hL2 := memLp_two_of_second_moment_one hX hsecond
  exact exists_sign_of_nonconstant_magnitude hL2 (hident.memLp_iff.mp hL2) hind hident hnonconst

theorem positive_quadrant_iff (u v : ℝ) :
    (0 < -u - v ∧ 0 < -u + v) ↔ u < -|v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · intro hu
      constructor <;> linarith
  · rw [abs_of_nonpos h]
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · intro hu
      constructor <;> linarith

/-- The fixed sign gives the actual positive-quadrant event for the paper's Z increment. -/
theorem exists_sign_positive_quadrant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hind : IndepFun X Y μ) (hident : IdentDistrib X Y μ μ)
    (hsecond : (∫ ω, (X ω) ^ 2 ∂μ) = 1)
    (hnonconst : ¬ ∃ r : ℝ, ∀ᵐ ω ∂μ, |X ω| = r) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧
      0 < μ {ω | 0 < -(σ * X ω) - σ * Y ω ∧ 0 < -(σ * X ω) + σ * Y ω} := by
  obtain ⟨σ, hσ, hpos⟩ := exists_sign_of_nonconstant_unit_second_moment hX hind hident hsecond hnonconst
  refine ⟨σ, hσ, ?_⟩
  have hnorm : |σ| = 1 := by rcases hσ with h | h <;> norm_num [h]
  simpa only [positive_quadrant_iff, abs_mul, hnorm, one_mul] using hpos

end KacLimitSet2611
