import KacChapterSeven.UniformEndpointSampling
import KacSecondMomentLimitSet.EndpointSelectedParameters

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from the six endpoint estimates of KacSecondMomentLimitSet.
The nonconcentration parameters are fixed before the choice of law. -/
open Polynomial Finset Matrix KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet
open scoped BigOperators Matrix

set_option maxHeartbeats 5000000 in
theorem uniform_all_degree_endpoint_block_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p < 1)
    (hGap : ∀ z : ℝ, ν.real (Set.Icc (z-r) (z+r)) ≤ 1-p) :
      ∀ (b S d h : ℕ), S ≤ b → 2 ≤ d → 4 * d ≤ 2 ^ (b - S) → ∀ H > 0,
        (iidCoefficientMeasure ν).real (endpointBlockRootEvent b S h) ≤
          4 * (2 : ℝ) ^ b / H ^ 2 +
            4 * (2 : ℝ) ^ b * endpointStripOnPrefixBound r p b S d h (2 * H) := by
  classical
  have hStrip := uniform_endpoint_strip_on_prefix_tail hr hp hpOne hGap
  intro b S d h hSb hd hMin H hH
  let P := iidCoefficientMeasure ν
  let I := Finset.Ico (2 ^ b) (2 * 2 ^ b)
  let Bound := endpointStripOnPrefixBound r p b S d h (2 * H)
  have hMpos : 0 < 2 * 2 ^ b := by positivity
  obtain ⟨E, hE, hPE, hPrefix⟩ := second_moment_endpoint_prefix_good hM hMean hSecond rowSign rowSign_abs hMpos hH
  let F (i : I × Bool × Bool) : Set (ℕ → ℝ) :=
    endpointCoefficientRow i.2.1 i.1.val ⁻¹'
      endpointPrefixRootEvent (fun j => (rowSign i.2.2) ^ j) i.1.val ((S + 1) * h)
        (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1 (2 * H)
  have hEach (i : I × Bool × Bool) : P.real (F i) ≤ Bound := by
    have hN := Finset.mem_Ico.mp i.1.property
    have hUpper : (i.1.val : ℝ) ≤ 2 * (2 : ℝ) ^ b := by exact_mod_cast hN.2.le
    have hPhase (j : ℕ) : |(rowSign i.2.2) ^ j| = 1 := by rw [abs_pow, rowSign_abs, one_pow]
    have hRaw := hStrip b S d i.1.val h hSb hd hMin (hN.1.trans (Nat.le_succ _)) hUpper
      (fun j => (rowSign i.2.2) ^ j) hPhase (2 * H) (by positivity)
    exact (measureReal_preimage_le_of_preserving (endpointCoefficientRow_preserving i.2.1 i.1.val) _).trans hRaw
  have hUnion : P.real (⋃ i : I × Bool × Bool, F i) ≤ 4 * (2 : ℝ) ^ b * Bound := by
    calc
      _ ≤ ∑ i : I × Bool × Bool, P.real (F i) := measureReal_iUnion_fintype_le F
      _ ≤ ∑ _i : I × Bool × Bool, Bound := sum_le_sum (fun i _ => hEach i)
      _ = _ := by
        have hCard : I.card = 2 ^ b := by dsimp only [I]; rw [Nat.card_Ico]; omega
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
          hCard, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        ring
  have hSub : endpointBlockRootEvent b S h ⊆ E ∪ ⋃ i : I × Bool × Bool, F i := by
    intro sample hSample
    by_cases hs : sample ∈ E
    · exact Or.inl hs
    obtain ⟨n, hn, reverse, σ, hCount⟩ := hSample
    have hN : n + 1 ≤ 2 * 2 ^ b := (Finset.mem_Ico.mp hn).2
    have hGood := hPrefix sample hs n hN reverse σ
    refine Or.inr (Set.mem_iUnion.mpr ⟨(⟨n, hn⟩, reverse, σ), ?_⟩)
    exact ⟨hGood, hCount⟩
  have hPE' : P.real E ≤ 4 * (2 : ℝ) ^ b / H ^ 2 := by
    convert hPE using 1
    push_cast
    ring
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add hPE' hUnion))

set_option maxHeartbeats 5000000 in
theorem uniform_endpoint_explicit_block_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p < 1)
    (hGap : ∀ z : ℝ, ν.real (Set.Icc (z-r) (z+r)) ≤ 1-p) :
      ∀ (b S d h : ℕ), S ≤ b → 2 ≤ d → 4 * d ≤ 2 ^ (b - S) →
        (iidCoefficientMeasure ν).real (endpointBlockRootEvent b S h) ≤ endpointBlockUpperBudget r p b S d h := by
  have hBlock := uniform_all_degree_endpoint_block_tail hM hMean hSecond hr hp hpOne hGap
  intro b S d h hSb hd hMin
  let m₀ := (2 : ℕ) ^ (b - S)
  have hm₀ : 0 < m₀ := by dsimp only [m₀]; positivity
  have hH := endpointPrefixHeight_pos hm₀ h
  have hRatio : (2 : ℝ) ^ b / (m₀ : ℝ) = (2 : ℝ) ^ S := by
    dsimp only [m₀]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ b = (2 : ℝ) ^ (b - S) * (2 : ℝ) ^ S by rw [← pow_add, Nat.sub_add_cancel hSb]]
    field_simp
  have hPrefix := endpoint_prefix_height_cost hm₀ h ((2 : ℝ) ^ b)
  rw [hRatio] at hPrefix
  have hRoots := endpoint_strip_height_budget hr hp b S d h hSb hd hMin
  have hRootsMul := mul_le_mul_of_nonneg_left hRoots (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ b)
  have hOriginal := hBlock b S d h hSb hd hMin (endpointPrefixHeight m₀ h) hH
  apply hOriginal.trans
  have hh := add_le_add hPrefix.le hRootsMul
  exact hh.trans_eq (by unfold endpointBlockUpperBudget endpointDimensionFactor; ring)

set_option maxHeartbeats 5000000 in
theorem uniform_endpoint_summable_probability
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p < 1)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      FiniteSecondMoment ν → (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      (∀ z : ℝ, ν.real (Set.Icc (z-r) (z+r)) ≤ 1-p) →
      (iidCoefficientMeasure ν).real (endpointBlockRootEvent b
        (endpointSpatialDepth B (dyadicLogScale b)) (endpointRootThreshold B ε (dyadicLogScale b))) ≤ endpointSummableBudget b := by
  let C := endpointDimensionMultiplier ε
  filter_upwards [endpoint_dyadic_parameter_geometry hB.le C,
    endpoint_selected_parameter_budget hB hε hr hp C (endpointDimensionMultiplier_lower ε)] with b hGeometry hBudget
  intro ν hν hM hMean hSecond hGap
  have hBlock := uniform_endpoint_explicit_block_budget hM hMean hSecond hr hp hpOne hGap
  have hd : 2 ≤ endpointAnchorDimension B C (dyadicLogScale b) := by
    unfold endpointAnchorDimension
    omega
  exact (hBlock b _ _ _ hGeometry.1 hd hGeometry.2.1).trans hBudget

end KacChapterSeven
