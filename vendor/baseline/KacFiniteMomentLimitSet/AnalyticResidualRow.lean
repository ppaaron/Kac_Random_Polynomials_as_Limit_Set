import KacFiniteMomentLimitSet.ComplexResidualTail
import KacFiniteMomentLimitSet.ComplexKernelMoments
import KacFiniteMomentLimitSet.ComplexSectionDerivative

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def centeredResidualRow (ν : Measure ℝ) (B : ℝ) (m : ℕ) (p : ℝ) (n : ℕ)
    (Z : ℕ → ℝ × ℝ) (j : ℕ) : ℝ :=
  filledResidual (sparseCutoff m p j) (Z (n - j)) -
    ∫ z, filledResidual (sparseCutoff m p j) z ∂filledPairLaw ν B

noncomputable def residualRowThreshold (ν : Measure ℝ) (p B a u : ℝ) : ℝ :=
  4 * (Real.sqrt ((Real.exp 1 * (4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν))) * 16 * u) +
    512 * Real.exp (-tailExponent p * a) * u)

theorem sparseCutoff_ge_base {m : ℕ} (_hm : 0 < m) {p : ℝ} (hp : 2 < p) (j : ℕ) :
    (m : ℝ) ^ (2 / (p + 2)) ≤ sparseCutoff m p j := by
  exact Real.rpow_le_rpow (Nat.cast_nonneg m) (le_add_of_nonneg_right (Nat.cast_nonneg j))
    (div_nonneg (by norm_num) (by linarith only [hp]))

theorem actual_signed_analytic_residual_row_tail {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B a u : ℝ} {m : ℕ} (hm : 0 < m) (hp : 2 < p)
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B)
    (hBase : B ≤ (m : ℝ) ^ (2 / (p + 2)))
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    {Z : Ω → ℕ → ℝ × ℝ}
    (hZ : MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)))
    {σ : ℝ} (hσ : |σ| = 1) {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (ha : a ≤ z.re)
    (hScale : (m : ℝ) ≤ 16 * Real.exp (2 * a)) (hu : 0 < u) (n : ℕ) :
    R.real {ω | residualRowThreshold ν p B a u <
      ‖complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (Z ω) j) n z‖} ≤ 4 * Real.exp (-u) := by
  let c (j : Fin (n + 1)) := ((Complex.cosh z)⁻¹ * Complex.tanh z ^ j.val) * (σ : ℂ) ^ j.val
  have hCnorm (j : Fin (n + 1)) : ‖c j‖ = ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j.val‖ := by
    simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hσ, one_pow, mul_one]
  have hα : 0 ≤ 2 / (p + 2) := by positivity
  have hα₁ : 2 / (p + 2) ≤ (1 : ℝ) := (div_le_one (by linarith only [hp])).mpr (by linarith only [hp])
  have hExponent : 2 * (2 / (p + 2)) - 1 = -tailExponent p := by linarith only [(tailExponent_identities hp).2.1]
  have hExpScale : (m : ℝ) ≤ 16 * Real.exp (2 * z.re) :=
    hScale.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha])) (by norm_num))
  have hBound (j : Fin (n + 1)) : ‖c j‖ * sparseCutoff m p j.val ≤ 128 * Real.exp (-tailExponent p * a) := by
    rw [hCnorm]
    have h := complex_kac_kernel_power_weight_enlarged hx hy hα hα₁ (Nat.cast_nonneg m) hExpScale j.val
    rw [hExponent] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr (tailExponent_pos hp).le))) (by norm_num))
  have hSquares : (∑ j : Fin (n + 1), ‖c j‖ ^ 2) ≤ (16 : ℝ) := by
    simp_rw [hCnorm]
    change (∑ j : Fin (n + 1), ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j.val‖ ^ 2) ≤ 16
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖(Complex.cosh z)⁻¹ * Complex.tanh z ^ j‖ ^ 2) (n + 1)]
    exact complex_kac_kernel_square_sum hx hy n
  have hIndex : Function.Injective (fun j : Fin (n + 1) => n - j.val) := by
    intro i j h
    apply Fin.ext
    change n - i.val = n - j.val at h
    have hi := i.isLt
    have hj := j.isLt
    omega
  have h := actual_complex_residual_tail hMass hB hp.le hM hZ (fun j : Fin (n + 1) => n - j.val) hIndex
    (fun j => sparseCutoff m p j.val) c (fun j => hBase.trans (sparseCutoff_ge_base hm hp j.val))
    (by positivity : 0 < 128 * Real.exp (-tailExponent p * a)) (by norm_num : (0 : ℝ) ≤ 16) hu hBound hSquares
  have hSum (ω : Ω) : (∑ j : Fin (n + 1), c j *
      (((filledResidual (sparseCutoff m p j.val) (Z ω (n - j.val)) -
        ∫ v, filledResidual (sparseCutoff m p j.val) v ∂filledPairLaw ν B : ℝ)) : ℂ)) =
      complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (Z ω) j) n z := by
    change (∑ j : Fin (n + 1), (((Complex.cosh z)⁻¹ * Complex.tanh z ^ j.val) * (σ : ℂ) ^ j.val) *
      (centeredResidualRow ν B m p n (Z ω) j.val : ℂ)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (((Complex.cosh z)⁻¹ * Complex.tanh z ^ j) * (σ : ℂ) ^ j) *
      (centeredResidualRow ν B m p n (Z ω) j : ℂ)) (n + 1)]
    unfold complexNormalizedSection
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simpa only [hSum, residualRowThreshold, show (4 : ℝ) * (128 * Real.exp (-tailExponent p * a)) * u =
    512 * Real.exp (-tailExponent p * a) * u by ring] using h

theorem actual_analytic_residual_row_tail {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p B a u : ℝ} {m : ℕ} (hm : 0 < m) (hp : 2 < p)
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B)
    (hBase : B ≤ (m : ℝ) ^ (2 / (p + 2)))
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    {Z : Ω → ℕ → ℝ × ℝ}
    (hZ : MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)))
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (ha : a ≤ z.re)
    (hScale : (m : ℝ) ≤ 16 * Real.exp (2 * a)) (hu : 0 < u) (n : ℕ) :
    R.real {ω | residualRowThreshold ν p B a u <
      ‖complexNormalizedSection (centeredResidualRow ν B m p n (Z ω)) n z‖} ≤ 4 * Real.exp (-u) := by
  simpa only [one_pow, one_mul] using actual_signed_analytic_residual_row_tail
    hm hp hMass hB hBase hM hZ (σ := 1) (by norm_num) hx hy ha hScale hu n

end KacFiniteMomentLimitSet
