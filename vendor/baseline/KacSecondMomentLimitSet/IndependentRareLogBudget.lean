import KacSecondMomentLimitSet.RareLogarithmicMoment

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem independent_rare_logarithmic_budget {C C₀ η : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hη : 0 < η) :
    ∃ q > 0, ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P],
      ∀ (W : ι → Ω → ℝ) (hW : ∀ i, Measurable (W i)) (E : ι → Set Ω)
        (hE : ∀ i, MeasurableSet (E i)),
      iIndepFun (fun i => (E i).indicator (W i)) P →
      (∀ i, Integrable (fun sample => Real.exp (W i sample)) P) →
      (∀ i, (∫ sample, Real.exp (W i sample) ∂P) ≤ C) →
      (∀ i, P.real (E i) ≤ q) →
      ∀ (S : Finset ι) (T : ℝ), 0 ≤ T → (S.card : ℝ) ≤ C₀ * T →
        P.real {sample | η * T ≤ ∑ i ∈ S, (E i).indicator (W i) sample} ≤ Real.exp (-(η / 4 * T)) := by
  let M := 8 * (C + 1) * (C₀ + 1) / η
  let q := η / (8 * M * (C₀ + 1))
  let α := M * q + C / M
  have hM : 0 < M := by dsimp only [M]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hBudget : α * C₀ ≤ η / 4 := by
    have hDen : 0 < 8 * (C₀ + 1) := by positivity
    have hMq : M * q = η / (8 * (C₀ + 1)) := by dsimp only [q]; field_simp
    have hCM : C / M ≤ η / (8 * (C₀ + 1)) := by
      apply (div_le_div_iff₀ hM hDen).mpr
      have hEtaM : η * M = 8 * (C + 1) * (C₀ + 1) := by dsimp only [M]; field_simp
      rw [hEtaM]
      nlinarith only [hC₀]
    have hSmall : α ≤ η / (4 * (C₀ + 1)) := by
      calc
        α ≤ η / (8 * (C₀ + 1)) + η / (8 * (C₀ + 1)) := by
          dsimp only [α]
          rw [hMq]
          exact add_le_add le_rfl hCM
        _ = _ := by field_simp <;> ring
    have hh := (le_div_iff₀ (show 0 < 4 * (C₀ + 1) by positivity)).mp hSmall
    nlinarith only [hh, hα]
  refine ⟨q, hq, ?_⟩
  intro Ω ι _ P _ W hW E hE hInd hExp hMoment hProb S T hT hCard
  let X (i : ι) := (E i).indicator (W i)
  have hEach (i : ι) := rare_logarithmic_exponential_moment (W i) (hW i) (E i) (hE i)
    (hExp i) hM (hMoment i) (hProb i)
  have hInput := independent_exponential_budget hInd (fun i => (hW i).indicator (hE i)) S (1 / 2)
    (fun _ => α) (fun i _ => (hEach i).1) (fun i _ => by
      exact (hEach i).2.trans_eq (by dsimp only [α]; ring))
  have hSum : (∑ _i ∈ S, α) ≤ (η / 4) * T := by
    calc
      _ = α * (S.card : ℝ) := by simp; ring
      _ ≤ α * (C₀ * T) := mul_le_mul_of_nonneg_left hCard hα
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hBudget hT]
  have hTail := measure_ge_le_exp_mul_mgf (X := fun sample => ∑ i ∈ S, X i sample)
    (η * T) (by norm_num : (0 : ℝ) ≤ 1 / 2) hInput.1
  apply hTail.trans
  calc
    _ ≤ Real.exp (-(1 / 2 : ℝ) * (η * T)) * Real.exp (∑ _i ∈ S, α) :=
      mul_le_mul_of_nonneg_left hInput.2 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hSum])

end KacSecondMomentLimitSet
