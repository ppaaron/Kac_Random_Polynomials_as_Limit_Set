import KacFiniteMomentLimitSet.FilteredHighCircleEnvelope
import KacFiniteMomentLimitSet.PhysicalDyadicDecomposition
import KacFiniteMomentLimitSet.GeometricBlockWeights

set_option autoImplicit false

open MeasureTheory Complex Metric Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem filteredHighDerivativeKernel_zero_index (E F : Finset ℕ) (t : ℝ) {h : ℕ} (hh : 0 < h) (q : ℕ) (z : ℂ) :
    filteredHighDerivativeKernel E F t h q 0 z = 0 := by
  simp only [filteredHighDerivativeKernel, Nat.cast_zero, zero_pow hh.ne', mul_zero, zero_mul,
    Complex.ofReal_zero, neg_zero, Complex.exp_zero]

theorem filteredHighCircleEnvelope_eq_double_sum {Ω : Type*} (X : ℕ → Ω → ℝ)
    (E F D : Finset ℕ) (t : ℝ) (h q : ℕ) (ω : Ω) :
    filteredHighCircleEnvelope X E F D t h q ω =
      2 * Real.circleAverage (fun z => ‖∑ i ∈ D, (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z‖)
        ((t + t / 2048 : ℝ) : ℂ) (t / 8) := by
  have hEval (z : ℂ) : (∑ i : D, (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z) =
      ∑ i ∈ D, (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z :=
    Finset.sum_coe_sort D (fun i : ℕ => (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z)
  simp only [filteredHighCircleEnvelope, centeredCoefficientCircleEnvelope, hEval]

set_option maxHeartbeats 1200000 in
theorem filtered_high_circle_envelope_le_block_sum {Ω : Type*} (X : ℕ → Ω → ℝ)
    (E F D : Finset ℕ) {t : ℝ} (ht : 0 < t) {h : ℕ} (hh : 0 < h) (q N : ℕ)
    (hD : D ⊆ Finset.range (2 ^ N)) (ω : Ω) :
    filteredHighCircleEnvelope X E F D t h q ω ≤
      ∑ k ∈ Finset.range N, filteredHighCircleEnvelope X E F (D ∩ physicalDyadicBlock k) t h q ω := by
  let G (D : Finset ℕ) (z : ℂ) := ∑ i ∈ D, (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z
  have hCont (D : Finset ℕ) : Continuous (G D) := by
    dsimp only [G, filteredHighDerivativeKernel]
    fun_prop
  have hSumCont : Continuous (fun z => ∑ k ∈ Finset.range N, ‖G (D ∩ physicalDyadicBlock k) z‖) := by
    fun_prop
  have hNorm (z : ℂ) : ‖G D z‖ ≤ ∑ k ∈ Finset.range N, ‖G (D ∩ physicalDyadicBlock k) z‖ := by
    have hEq := sum_eq_sum_physicalDyadicBlocks
      (fun i => (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z)
      (by
        change (X 0 ω : ℂ) * filteredHighDerivativeKernel E F t h q 0 z = 0
        rw [filteredHighDerivativeKernel_zero_index E F t hh q z, mul_zero]) D hD
    change G D z = ∑ k ∈ Finset.range N, G (D ∩ physicalDyadicBlock k) z at hEq
    rw [hEq]
    exact norm_sum_le _ _
  have hR : 0 ≤ t / 8 := (div_pos ht (by norm_num)).le
  have hAvg := Real.circleAverage_mono (c := ((t + t / 2048 : ℝ) : ℂ))
    ((hCont D).norm.continuousOn.circleIntegrable hR)
    (hSumCont.continuousOn.circleIntegrable hR) (fun z _ => hNorm z)
  rw [Real.circleAverage_fun_sum
    (fun k (_ : k ∈ Finset.range N) => (hCont (D ∩ physicalDyadicBlock k)).norm.continuousOn.circleIntegrable hR)] at hAvg
  have hFinal := mul_le_mul_of_nonneg_left hAvg (by norm_num : (0 : ℝ) ≤ 2)
  simp_rw [filteredHighCircleEnvelope_eq_double_sum]
  simpa only [G, Finset.mul_sum] using hFinal

theorem filtered_high_circle_bad_subset_blocks {Ω : Type*} (X : ℕ → Ω → ℝ)
    (E F D : Finset ℕ) {t b r : ℝ} (ht : 0 < t) (hb : 0 < b) (hr : 0 < r)
    {h : ℕ} (hh : 0 < h) (q N u : ℕ) (hD : D ⊆ Finset.range (2 ^ N)) :
    {ω | r ≤ filteredHighCircleEnvelope X E F D t h q ω} ⊆
      ⋃ k : Fin N, {ω | geometricBlockWeight b u k * r ≤
        filteredHighCircleEnvelope X E F (D ∩ physicalDyadicBlock k) t h q ω} := by
  intro ω hω
  by_contra hNot
  have hEach (k : ℕ) (hk : k ∈ Finset.range N) :
      filteredHighCircleEnvelope X E F (D ∩ physicalDyadicBlock k) t h q ω ≤ geometricBlockWeight b u k * r := by
    have hNo : ¬ geometricBlockWeight b u k * r ≤
        filteredHighCircleEnvelope X E F (D ∩ physicalDyadicBlock k) t h q ω := by
      intro h
      exact hNot (Set.mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, h⟩)
    exact (lt_of_not_ge hNo).le
  have hSum : (∑ k ∈ Finset.range N, filteredHighCircleEnvelope X E F (D ∩ physicalDyadicBlock k) t h q ω) ≤ (1 / 8) * r := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, geometricBlockWeight b u k * r := Finset.sum_le_sum hEach
      _ = (∑ k ∈ Finset.range N, geometricBlockWeight b u k) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (geometricBlockWeight_row_sum hb _ _) hr.le
  have hBoundFull := (filtered_high_circle_envelope_le_block_sum X E F D ht hh q N hD ω).trans hSum
  have hω' : r ≤ filteredHighCircleEnvelope X E F D t h q ω := hω
  linarith only [hBoundFull, hω', hr]

end KacFiniteMomentLimitSet
