import KacFiniteMomentLimitSet.SpectralGridEnergy

set_option autoImplicit false

open MeasureTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem spectralGridWave_alias {b : ℝ} (hb : 0 < b) (i l : ℕ) (freq : ℝ) :
    spectralGridWave b i (freq + 2 * Real.pi * (l : ℝ) / b) = spectralGridWave b i freq := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hArgument : Complex.I * ((b * (freq + 2 * Real.pi * (l : ℝ) / b) * (i : ℝ) : ℝ) : ℂ) =
      Complex.I * ((b * freq * (i : ℝ) : ℝ) : ℂ) + ((l * i : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    <;> ring
  unfold spectralGridWave
  rw [hArgument, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem spectralGridAmplitude_alias (N : ℕ) (A : Fin N → ℂ) {b : ℝ} (hb : 0 < b) (l : ℕ) (freq : ℝ) :
    spectralGridAmplitude N A b (freq + 2 * Real.pi * (l : ℝ) / b) = spectralGridAmplitude N A b freq := by
  unfold spectralGridAmplitude
  apply sum_congr rfl
  intro i _
  rw [spectralGridWave_alias hb]

theorem spectralGridAmplitude_continuous (N : ℕ) (A : Fin N → ℂ) (b : ℝ) :
    Continuous (spectralGridAmplitude N A b) := by
  unfold spectralGridAmplitude spectralGridWave
  exact continuous_finset_sum _ (fun i _ => by fun_prop)

end KacFiniteMomentLimitSet
