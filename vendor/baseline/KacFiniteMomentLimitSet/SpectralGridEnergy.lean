import KacFiniteMomentLimitSet.SpectralGridOrthogonality

set_option autoImplicit false

open MeasureTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def spectralGridWave (b : ℝ) (i : ℕ) (freq : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((b * freq * (i : ℝ) : ℝ) : ℂ))

noncomputable def spectralGridAmplitude (N : ℕ) (A : Fin N → ℂ) (b freq : ℝ) : ℂ :=
  ∑ i : Fin N, A i * spectralGridWave b i.val freq

theorem spectralGridWave_mul_conj (b freq : ℝ) (i j : ℕ) :
    spectralGridWave b i freq * (starRingEnd ℂ) (spectralGridWave b j freq) =
      Complex.exp (Complex.I * ((b * freq * ((i : ℝ) - (j : ℝ)) : ℝ) : ℂ)) := by
  unfold spectralGridWave
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem spectralGridAmplitude_square_expansion (N : ℕ) (A : Fin N → ℂ) (b freq : ℝ) :
    ((‖spectralGridAmplitude N A b freq‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N, A i * (starRingEnd ℂ) (A j) *
        Complex.exp (Complex.I * ((b * freq * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ)) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  unfold spectralGridAmplitude
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  calc
    _ = (A i * (starRingEnd ℂ) (A j)) *
        (spectralGridWave b i.val freq * (starRingEnd ℂ) (spectralGridWave b j.val freq)) := by ring
    _ = _ := by rw [spectralGridWave_mul_conj]

set_option backward.isDefEq.respectTransparency false in
theorem spectral_grid_amplitude_energy (N : ℕ) (A : Fin N → ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ freq : ℝ in -Real.pi / b..Real.pi / b, ‖spectralGridAmplitude N A b freq‖ ^ 2) =
      (2 * Real.pi / b) * (∑ i : Fin N, ‖A i‖ ^ 2) := by
  classical
  have hTerm (i j : Fin N) : IntervalIntegrable (fun freq : ℝ => A i * (starRingEnd ℂ) (A j) *
      Complex.exp (Complex.I * ((b * freq * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ))) volume (-Real.pi / b) (Real.pi / b) := by
    have hContinuous : Continuous (fun freq : ℝ => A i * (starRingEnd ℂ) (A j) *
      Complex.exp (Complex.I * ((b * freq * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ))) := by fun_prop
    exact hContinuous.intervalIntegrable _ _
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_sum]
  have hFun : (fun freq : ℝ => ((‖spectralGridAmplitude N A b freq‖ ^ 2 : ℝ) : ℂ)) =
      (fun freq : ℝ => ∑ i : Fin N, ∑ j : Fin N, A i * (starRingEnd ℂ) (A j) *
        Complex.exp (Complex.I * ((b * freq * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ))) :=
    funext (spectralGridAmplitude_square_expansion N A b)
  have hRow (i : Fin N) : IntervalIntegrable (fun freq : ℝ => ∑ j : Fin N, A i * (starRingEnd ℂ) (A j) *
      Complex.exp (Complex.I * ((b * freq * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ))) volume (-Real.pi / b) (Real.pi / b) := by
    have hContinuous : Continuous (fun freq : ℝ => ∑ j : Fin N, A i * (starRingEnd ℂ) (A j) *
        Complex.exp (Complex.I * ((b * freq * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ))) :=
      continuous_finset_sum _ (fun j _ => by fun_prop)
    exact hContinuous.intervalIntegrable _ _
  rw [hFun, intervalIntegral.integral_finset_sum (fun i _ => hRow i)]
  have hPoint (i : Fin N) :
      (∫ freq : ℝ in -Real.pi / b..Real.pi / b, ∑ j : Fin N, A i * (starRingEnd ℂ) (A j) *
        Complex.exp (Complex.I * ((b * freq * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ))) =
        ((2 * Real.pi / b : ℝ) : ℂ) * ((‖A i‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_finset_sum (fun j _ => hTerm i j)]
    simp_rw [intervalIntegral.integral_const_mul, spectral_grid_exponential_integral hb]
    simp only [Fin.val_inj, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_pos, Complex.mul_conj, ← Complex.sq_norm]
    ring
  simp_rw [hPoint]
  rw [mul_sum]

end KacFiniteMomentLimitSet
