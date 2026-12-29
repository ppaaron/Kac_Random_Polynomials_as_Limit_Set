import KacFiniteMomentLimitSet.ConditionalCoefficientExponential
import KacFiniteMomentLimitSet.ProductPathLaws
import KacLimitSet2611.IndependentLocalMGFTail

set_option autoImplicit false

/-! Stochastic bounds for incomplete coupling blocks. Independence is
used within each marginal sequence; the two sequences may be coupled. -/

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def partialBlockThreshold (B u : ℝ) (L : ℕ) : ℝ :=
  4 * (Real.sqrt ((L : ℝ) * (2 * Real.exp 1) * u) + 2 * B * u)

theorem coupled_partial_sum_error_tail
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {Y Z : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hYInd : iIndepFun Y R) (hZInd : iIndepFun Z R) {B u : ℝ} (hB : 0 < B) (hu : 0 < u)
    (hYMgf : ∀ i t, |t| ≤ 1 / (2 * B) → Integrable (fun ω => Real.exp (t * Y i ω)) R ∧
      mgf (Y i) R t ≤ Real.exp (t ^ 2 * (2 * Real.exp 1)))
    (hZMgf : ∀ i t, |t| ≤ 1 / (2 * B) → Integrable (fun ω => Real.exp (t * Z i ω)) R ∧
      mgf (Z i) R t ≤ Real.exp (t ^ 2 * (2 * Real.exp 1))) (S : Finset ℕ) :
    R.real {ω | partialBlockThreshold B u S.card < |∑ i ∈ S, (Y i ω - Z i ω)|} ≤ 4 * Real.exp (-u) := by
  let v := (S.card : ℝ) * (2 * Real.exp 1)
  let r := 1 / (2 * B)
  let L := Real.sqrt (v * u) + u / r
  have hr : 0 < r := by dsimp [r]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hSum : (∑ _i ∈ S, (2 * Real.exp 1)) ≤ v := by simp [v]
  have hYT := measureReal_abs_independent_sum_gt_le_of_local_mgf hY hYInd S
    (fun _ => 2 * Real.exp 1) hr hu hv hSum (fun t ht i _ => hYMgf i t ht)
  have hZT := measureReal_abs_independent_sum_gt_le_of_local_mgf hZ hZInd S
    (fun _ => 2 * Real.exp 1) hr hu hv hSum (fun t ht i _ => hZMgf i t ht)
  have hRecip : u / r = 2 * B * u := by dsimp [r]; field_simp
  have hThreshold : partialBlockThreshold B u S.card = 4 * L := by
    dsimp [partialBlockThreshold, L, v]
    rw [hRecip]
  have hSub : {ω | partialBlockThreshold B u S.card < |∑ i ∈ S, (Y i ω - Z i ω)|} ⊆
      {ω | 2 * L < |∑ i ∈ S, Y i ω|} ∪ {ω | 2 * L < |∑ i ∈ S, Z i ω|} := by
    intro ω hω
    by_contra hNot
    have hNotY : |∑ i ∈ S, Y i ω| ≤ 2 * L := not_lt.mp (fun h => hNot (Or.inl h))
    have hNotZ : |∑ i ∈ S, Z i ω| ≤ 2 * L := not_lt.mp (fun h => hNot (Or.inr h))
    change partialBlockThreshold B u S.card < |∑ i ∈ S, (Y i ω - Z i ω)| at hω
    rw [hThreshold, Finset.sum_sub_distrib] at hω
    linarith only [abs_sub (∑ i ∈ S, Y i ω) (∑ i ∈ S, Z i ω), hω, hNotY, hNotZ]
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hYT hZT).trans_eq (by ring)))

theorem conditional_path_local_mgf
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {η : Ω → ℕ → ℝ} {p B : ℝ}
    (hη : MeasurePreserving η R (iidCoefficientMeasure (smallCoefficientLaw ν B)))
    (hB : 0 < B) (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMass : 1 / 2 ≤ ν.real (truncationSet B)) (hVar : truncationVariance ν B ≤ 2) :
    iIndepFun (fun i => fun ω => η ω i - truncationMean ν B) R ∧
      ∀ i t, |t| ≤ 1 / (2 * B) →
        Integrable (fun ω => Real.exp (t * (η ω i - truncationMean ν B))) R ∧
        mgf (fun ω => η ω i - truncationMean ν B) R t ≤ Real.exp (t ^ 2 * (2 * Real.exp 1)) := by
  letI := smallCoefficientLaw_probability (truncation_mass_ne_zero hMass)
  have hInd := (product_path_coordinate_independent hη).comp
    (fun _ : ℕ => fun x : ℝ => x - truncationMean ν B) (fun _ => measurable_id.sub_const _)
  refine ⟨hInd, ?_⟩
  intro i t ht
  have hScalar := conditional_centered_local_mgf hB hp hM hMass hVar ht
  have h := exponential_integral_pullback (product_path_coordinate_preserving hη i)
    (fun x => x - truncationMean ν B) (measurable_id.sub_const _) t (Real.exp (t ^ 2 * (2 * Real.exp 1)))
    ⟨hScalar.1, by simpa only [mul_comm] using hScalar.2⟩
  exact h

theorem gaussian_path_local_mgf
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {g : Ω → ℕ → ℝ} (hg : MeasurePreserving g R gaussianCoefficientMeasure) {σ : ℝ} (hσ : σ ^ 2 ≤ 2) :
    iIndepFun (fun i => fun ω => σ * g ω i) R ∧
      ∀ i t, Integrable (fun ω => Real.exp (t * (σ * g ω i))) R ∧
        mgf (fun ω => σ * g ω i) R t ≤ Real.exp (t ^ 2 * (2 * Real.exp 1)) := by
  have hInd := (product_path_coordinate_independent hg).comp
    (fun _ : ℕ => fun x : ℝ => σ * x) (fun _ => measurable_id.const_mul _)
  refine ⟨hInd, ?_⟩
  intro i t
  have hScalar := scaled_standardGaussian_local_mgf (t := t) hσ
  exact exponential_integral_pullback (product_path_coordinate_preserving hg i)
    (fun x => σ * x) (measurable_id.const_mul _) t (Real.exp (t ^ 2 * (2 * Real.exp 1)))
    ⟨hScalar.1, by simpa only [mul_comm] using hScalar.2⟩

end KacFiniteMomentLimitSet
