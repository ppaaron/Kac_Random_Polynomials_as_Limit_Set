import KacFiniteMomentLimitSet.BoundedLocalMGF

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem independent_weighted_centered_local_mgf
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (B V c : ι → ℝ) (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i)
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ V i)
    {L t : ℝ} (hL : 0 < L) (hRadius : ∀ i, |c i| * B i ≤ L)
    (hVariance : (∑ i, V i * c i ^ 2) ≤ L ^ 2) (ht : |t| ≤ 1 / L) :
    Integrable (fun ω => Real.exp (t * ∑ i, c i * X i ω)) P ∧
      mgf (fun ω => ∑ i, c i * X i ω) P t ≤ Real.exp (Real.exp 1 * L ^ 2 * t ^ 2) := by
  have hMem (i : ι) : MemLp (X i) 2 P := MemLp.of_bound (hX i).aestronglyMeasurable (B i)
    ((hBound i).mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω))
  let Y (i : ι) (ω : Ω) := c i * X i ω
  have hY (i : ι) : Measurable (Y i) := (hX i).const_mul (c i)
  have hYInd : iIndepFun Y P := hInd.comp (fun i x => c i * x) (fun _ => measurable_const.mul measurable_id)
  have hOne (i : ι) : Integrable (fun ω => Real.exp (t * Y i ω)) P ∧
      mgf (Y i) P t ≤ Real.exp (t ^ 2 * (Real.exp 1 * (V i * c i ^ 2))) := by
    have hScale : |t * c i| * B i ≤ 1 := by
      rw [abs_mul]
      calc
        _ = |t| * (|c i| * B i) := by ring
        _ ≤ |t| * L := mul_le_mul_of_nonneg_left (hRadius i) (abs_nonneg t)
        _ ≤ 1 := (le_div_iff₀ hL).mp ht
    have h := bounded_centered_local_mgf (hX i) (hMem i) (hBound i) (hMean i) (hSecond i) hScale
    refine ⟨by simpa only [Y, mul_assoc] using h.1, ?_⟩
    convert h.2 using 1
    · simp only [Y, mgf, mul_assoc]
    · congr 1
      ring
  have hSum := local_mgf_sum_of_iIndepFun hY hYInd Finset.univ (fun i => Real.exp 1 * (V i * c i ^ 2)) t
    (fun i _ => hOne i)
  have hV : (∑ i, Real.exp 1 * (V i * c i ^ 2)) ≤ Real.exp 1 * L ^ 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hVariance (Real.exp_pos _).le
  refine ⟨hSum.1, hSum.2.trans ?_⟩
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hV (sq_nonneg t)
  nlinarith only [h]

theorem independent_weighted_centered_absolute_exponential
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (B V c : ι → ℝ) (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i)
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ V i)
    {L : ℝ} (hL : 0 < L) (hRadius : ∀ i, |c i| * B i ≤ L)
    (hVariance : (∑ i, V i * c i ^ 2) ≤ L ^ 2) :
    Integrable (fun ω => Real.exp (|∑ i, c i * X i ω| / L)) P ∧
      (∫ ω, Real.exp (|∑ i, c i * X i ω| / L) ∂P) ≤ 2 * Real.exp (Real.exp 1) := by
  have hPlus := independent_weighted_centered_local_mgf X hX hInd B V c hBound hMean hSecond
    hL hRadius hVariance (t := 1 / L) (by rw [abs_of_pos (one_div_pos.mpr hL)])
  have hMinus := independent_weighted_centered_local_mgf X hX hInd B V c hBound hMean hSecond
    hL hRadius hVariance (t := -(1 / L)) (by rw [abs_neg, abs_of_pos (one_div_pos.mpr hL)])
  have hPlusExp : Real.exp 1 * L ^ 2 * (1 / L) ^ 2 = Real.exp 1 := by field_simp
  rw [hPlusExp] at hPlus
  rw [neg_sq, hPlusExp] at hMinus
  have hMeas : Measurable (fun ω => ∑ i, c i * X i ω) := Finset.measurable_sum _ (fun i _ => (hX i).const_mul _)
  have h := absolute_exponential_of_two_mgf_bounds hMeas (one_div_pos.mpr hL).le hPlus hMinus
  simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm L⁻¹] using h

end KacFiniteMomentLimitSet
