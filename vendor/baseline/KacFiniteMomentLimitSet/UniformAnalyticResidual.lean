import KacFiniteMomentLimitSet.AnalyticResidualRow
import KacFiniteMomentLimitSet.ComplexGridSupremumTail

set_option autoImplicit false

/-! A uniform analytic residual estimate on a complex rectangle, derived
from the actual filled-pair law and explicit numerical parameters. -/

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

theorem centeredResidualRow_ae_bounded {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B : ℝ} {m : ℕ} (hm : 0 < m) (hp : 2 < p)
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B)
    (hBase : B ≤ (m : ℝ) ^ (2 / (p + 2)))
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    {Z : Ω → ℕ → ℝ × ℝ}
    (hZ : MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B))) (n : ℕ) :
    ∀ᵐ ω ∂ R, ∀ j ≤ n, |centeredResidualRow ν B m p n (Z ω) j| ≤ 4 * ((m : ℝ) + n) := by
  letI := filledPairLaw_probability hMass
  have hCenter (j : ℕ) : ∀ᵐ ω ∂ R,
      |centeredResidualRow ν B m p n (Z ω) j| ≤ 4 * sparseCutoff m p j := by
    exact (product_path_coordinate_preserving hZ (n - j)).quasiMeasurePreserving.ae
      (filledResidual_centered_bounds hMass hB (hBase.trans (sparseCutoff_ge_base hm hp j)) hp.le hM).1
  filter_upwards [ae_all_iff.mpr hCenter] with ω hω
  intro j hj
  have hOne : 1 ≤ (m : ℝ) + j := by
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [hm₁, Nat.cast_nonneg (α := ℝ) j]
  have hα₁ : 2 / (p + 2) ≤ (1 : ℝ) := (div_le_one (by linarith only [hp])).mpr (by linarith only [hp])
  have hPower : sparseCutoff m p j ≤ (m : ℝ) + j := by
    simpa only [sparseCutoff, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne hα₁
  have hjCast : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  exact (hω j).trans (by linarith only [hPower, hjCast])

theorem actual_signed_analytic_residual_rectangle_tail {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B a b h δ ε u : ℝ} {m : ℕ} (hm : 0 < m) (hp : 2 < p)
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B)
    (hBase : B ≤ (m : ℝ) ^ (2 / (p + 2)))
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    {Z : Ω → ℕ → ℝ × ℝ}
    (hZ : MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)))
    {σ : ℝ} (hσ : |σ| = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) (hh₁ : h ≤ 1 / 4) (hδ : 0 < δ)
    (hScale : (m : ℝ) ≤ 16 * Real.exp (2 * a)) (hu : 0 < u) (n : ℕ)
    (hPoint : residualRowThreshold ν p B a u ≤ ε / 2)
    (hGrid : 2 * (40 * ((m : ℝ) + n) * ((n : ℝ) + 1) ^ 2) * δ ≤ ε / 2) :
    R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε <
      ‖complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (Z ω) j) n z‖} ≤
      (((⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) : ℕ) : ℝ) * (4 * Real.exp (-u)) := by
  have hBound := centeredResidualRow_ae_bounded hm hp hMass hB hBase hM hZ n
  apply complex_rectangle_supremum_tail
    (fun ω z => complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (Z ω) j) n z)
    hab hh hδ (by positivity) (by positivity) hGrid
  · filter_upwards [hBound] with ω hω
    intro z hz w hw
    have hSigned : ∀ j ≤ n, |σ ^ j * centeredResidualRow ν B m p n (Z ω) j| ≤ 4 * ((m : ℝ) + n) := by
      intro j hj
      simpa only [abs_mul, abs_pow, hσ, one_pow, one_mul] using hω j hj
    have h := complexNormalizedSection_strip_lipschitz (by positivity : 0 ≤ 4 * ((m : ℝ) + n)) hSigned
      ⟨ha.trans hw.1.1, hw.2.trans hh₁⟩ ⟨ha.trans hz.1.1, hz.2.trans hh₁⟩
    convert h using 1 <;> ring
  · intro z hz
    apply (measureReal_mono (fun ω hω => lt_of_le_of_lt hPoint hω)).trans
    exact actual_signed_analytic_residual_row_tail hm hp hMass hB hBase hM hZ hσ
      (ha.trans hz.1.1) (hz.2.trans hh₁) hz.1.1 hScale hu n

theorem actual_analytic_residual_rectangle_tail {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B a b h δ ε u : ℝ} {m : ℕ} (hm : 0 < m) (hp : 2 < p)
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B)
    (hBase : B ≤ (m : ℝ) ^ (2 / (p + 2)))
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    {Z : Ω → ℕ → ℝ × ℝ}
    (hZ : MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)))
    (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) (hh₁ : h ≤ 1 / 4) (hδ : 0 < δ)
    (hScale : (m : ℝ) ≤ 16 * Real.exp (2 * a)) (hu : 0 < u) (n : ℕ)
    (hPoint : residualRowThreshold ν p B a u ≤ ε / 2)
    (hGrid : 2 * (40 * ((m : ℝ) + n) * ((n : ℝ) + 1) ^ 2) * δ ≤ ε / 2) :
    R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε <
      ‖complexNormalizedSection (centeredResidualRow ν B m p n (Z ω)) n z‖} ≤
      (((⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) : ℕ) : ℝ) * (4 * Real.exp (-u)) := by
  simpa only [one_pow, one_mul] using actual_signed_analytic_residual_rectangle_tail
    hm hp hMass hB hBase hM hZ (σ := 1) (by norm_num) ha hab hh hh₁ hδ hScale hu n hPoint hGrid

end KacFiniteMomentLimitSet
