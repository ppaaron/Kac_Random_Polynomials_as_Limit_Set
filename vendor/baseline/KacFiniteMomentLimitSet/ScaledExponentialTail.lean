import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KacFiniteMomentLimitSet

theorem measureReal_ge_le_of_scaled_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) {L M : ℝ} (hL : 0 < L)
    (hInt : Integrable (fun ω => Real.exp (Y ω / L)) P)
    (hBound : (∫ ω, Real.exp (Y ω / L) ∂P) ≤ M) (r : ℝ) :
    P.real {ω | r ≤ Y ω} ≤ M * Real.exp (-r / L) := by
  have hInt' : Integrable (fun ω => Real.exp ((1 / L) * Y ω)) P := by
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hInt
  have hMgf : mgf Y P (1 / L) ≤ M := by
    simpa only [mgf, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hBound
  have h := measure_ge_le_exp_mul_mgf (X := Y) r (show 0 ≤ 1 / L by positivity) hInt'
  calc
    _ ≤ Real.exp (-(1 / L) * r) * mgf Y P (1 / L) := h
    _ ≤ Real.exp (-(1 / L) * r) * M := mul_le_mul_of_nonneg_left hMgf (Real.exp_pos _).le
    _ = _ := by rw [show -(1 / L) * r = -r / L by ring]; ring

end KacFiniteMomentLimitSet
