import KacFiniteMomentLimitSet.ComplexGridBudget
import KacFiniteMomentLimitSet.UniformAnalyticResidual
import KacFiniteMomentLimitSet.ResidualThresholdScales
import KacFiniteMomentLimitSet.GaussianCoreTailScales
import KacFiniteMomentLimitSet.UniformGaussianSection

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_residual_rectangle_row_probability {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p κ : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (hκ : 0 < κ) (hκ₁ : κ < 1) (D E : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      let m := sparseBlockScale T q
      let B := (m : ℝ) ^ (2 / (p + 2))
      (m : ℝ) ≤ 4 * Real.exp T → ∀ R : Measure Ω, IsProbabilityMeasure R →
      ∀ Z : Ω → ℕ → ℝ × ℝ,
        MeasurePreserving Z R (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)) →
        ν (truncationSet B) ≠ 0 → ∀ n : ℕ, (n : ℝ) + 1 ≤ 4 * Real.exp T →
      ∀ σ : ℝ, |σ| = 1 →
        R.real {ω | ∃ z : ℂ, z.re ∈ Icc (Real.log (m : ℝ) / 2) (gaussianCoreRight T) ∧ |z.im| ≤ 1 / 4 ∧
          2 * Real.exp (-D * T ^ κ) < ‖complexNormalizedSection
            (fun j => σ ^ j * centeredResidualRow ν B m p n (Z ω) j) n z‖} ≤ Real.exp (-E * T) := by
  have hTolerance := sparseBlockScale_uniform_residual_tolerance ν hp hκ hκ₁ (by norm_num : (0 : ℝ) ≤ 1) 0 D
  have hGrid := eventually_complex_grid_lipschitz_accuracy hκ hκ₁ 5120 0 D
  have hProb := eventually_double_exponential_budget hκ (by norm_num : (0 : ℝ) < 1) 4 21 E
  filter_upwards [hTolerance, hGrid, hProb, eventually_rectangle_grid_exponential_budget,
    eventually_ge_atTop (1 : ℝ)] with T hTolerance hGrid hProb hCard hT
  intro q hq hqSmall m B hmUpper R hR Z hZ hMass n hn σ hσ
  letI : IsProbabilityMeasure R := hR
  have hm : 0 < m := sparseBlockScale_pos T q
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 ≤ Real.log (m : ℝ) / 2 := div_nonneg (Real.log_nonneg hm₁) (by norm_num)
  have hb : gaussianCoreRight T ≤ T := by
    unfold gaussianCoreRight
    linarith only [Real.log_nonneg hT, hT]
  by_cases hab : Real.log (m : ℝ) / 2 ≤ gaussianCoreRight T
  · have hPoint : residualRowThreshold ν p B (Real.log (m : ℝ) / 2) (Real.exp (T ^ κ)) ≤ Real.exp (-D * T ^ κ) := by
      simpa only [mul_one, one_mul, sub_zero] using hTolerance q hq hqSmall
    have hLip := residual_derivative_exponential_budget hmUpper hn
    have hAccuracy : 2 * (40 * ((m : ℝ) + n) * ((n : ℝ) + 1) ^ 2) * Real.exp (-10 * T) ≤ Real.exp (-D * T ^ κ) / 2 :=
      hGrid _ (by simpa only [Real.rpow_zero, mul_one] using hLip)
    have hScale : (m : ℝ) ≤ 16 * Real.exp (2 * (Real.log (m : ℝ) / 2)) := by
      rw [show 2 * (Real.log (m : ℝ) / 2) = Real.log (m : ℝ) by ring, Real.exp_log hm₀]
      linarith only [hm₀]
    have hRow := actual_signed_analytic_residual_rectangle_tail hm hp hMass
      (δ := Real.exp (-10 * T)) (u := Real.exp (T ^ κ))
      (Real.rpow_pos_of_pos hm₀ _) (le_refl B) hM hZ hσ ha hab
      (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl (Real.exp_pos _) hScale (Real.exp_pos _) n
      (ε := 2 * Real.exp (-D * T ^ κ)) (by linarith only [hPoint])
      (by have hPos := Real.exp_pos (-D * T ^ κ); linarith only [hAccuracy, hPos])
    apply hRow.trans
    calc
      _ ≤ Real.exp (21 * T) * (4 * Real.exp (-Real.exp (T ^ κ))) :=
        mul_le_mul_of_nonneg_right (hCard _ _ _ ha hab hb (by norm_num) le_rfl) (by positivity)
      _ = 4 * Real.exp (21 * T) * Real.exp (-Real.exp (1 * T ^ κ)) := by rw [one_mul]; ring
      _ ≤ _ := hProb
  · have hEmpty : {ω | ∃ z : ℂ, z.re ∈ Icc (Real.log (m : ℝ) / 2) (gaussianCoreRight T) ∧ |z.im| ≤ 1 / 4 ∧
          2 * Real.exp (-D * T ^ κ) < ‖complexNormalizedSection
            (fun j => σ ^ j * centeredResidualRow ν B m p n (Z ω) j) n z‖} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨z, hz, _⟩
      exact hab (hz.1.trans hz.2)
    rw [hEmpty, measureReal_empty]
    exact (Real.exp_pos _).le

theorem eventually_gaussian_rectangle_row_probability {Ω : Type*} [MeasurableSpace Ω]
    {κ E : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hE : 0 ≤ E) :
    ∀ᶠ T : ℝ in atTop, ∀ R : Measure Ω, IsProbabilityMeasure R →
      ∀ Z : Ω → ℕ → ℝ, MeasurePreserving Z R KacLimitSet2611.gaussianCoefficientMeasure →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → ∀ n N : ℕ, n ≤ N → (N : ℝ) + 1 ≤ 4 * Real.exp T →
      ∀ σ : ℝ, |σ| = 1 →
        R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ 1 / 4 ∧ 32 * ((E + 30) * T) <
          ‖complexNormalizedSection (fun j => σ ^ j * Z ω (n - j)) n z‖} ≤ Real.exp (-E * T) := by
  have hGrid := eventually_complex_grid_lipschitz_accuracy hκ hκ₁ (640 * (E + 30)) 1 0
  have hConst := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 9))).eventually
    (eventually_ge_atTop (gaussianEnvelopeConstant + 4))
  filter_upwards [hGrid, hConst, eventually_rectangle_grid_exponential_budget,
    eventually_ge_atTop (1 : ℝ)] with T hGrid hConst hCard hT
  intro R hR Z hZ a b ha hab hb n N hn hN σ hσ
  letI : IsProbabilityMeasure R := hR
  have hU : 1 ≤ (E + 30) * T := by nlinarith only [hT, hE]
  have hU₀ : 0 < (E + 30) * T := zero_lt_one.trans_le hU
  have hLip := gaussian_derivative_exponential_budget (zero_le_one.trans hT) (by linarith only [hE] : 0 ≤ E + 30) hN
  have hAccuracy : 2 * (10 * ((E + 30) * T * ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ 2) * Real.exp (-10 * T) ≤ (1 : ℝ) / 2 := by
    simpa only [zero_mul, neg_zero, Real.exp_zero] using hGrid _ (by simpa only [Real.rpow_one] using hLip)
  have hRow := gaussian_complex_section_rectangle_tail hZ hσ hU hU₀ hn ha hab
    (δ := Real.exp (-10 * T))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl (Real.exp_pos _) (ε := 32 * ((E + 30) * T))
    (by have h := gaussianSectionThreshold_le hU; linarith only [h]) (by linarith only [hAccuracy, hU])
  apply hRow.trans
  have hEnv : Real.exp (-((E + 30) * T)) ≤ Real.exp (-((E + 9) * T)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hT])
  calc
    _ ≤ gaussianEnvelopeConstant * Real.exp (-((E + 9) * T)) +
        Real.exp (21 * T) * (4 * Real.exp (-((E + 30) * T))) :=
      add_le_add (mul_le_mul_of_nonneg_left hEnv gaussianEnvelopeConstant_nonneg)
        (mul_le_mul_of_nonneg_right (hCard a b (1 / 4) ha hab hb (by norm_num) le_rfl) (by positivity))
    _ = (gaussianEnvelopeConstant + 4) * Real.exp (-((E + 9) * T)) := by
      have hExp : Real.exp (21 * T) * Real.exp (-((E + 30) * T)) = Real.exp (-((E + 9) * T)) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith only [hExp]
    _ ≤ Real.exp (9 * T) * Real.exp (-((E + 9) * T)) := mul_le_mul_of_nonneg_right hConst (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
