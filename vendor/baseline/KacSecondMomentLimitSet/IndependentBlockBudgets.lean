import KacFiniteMomentLimitSet.BernoulliExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem independent_rare_block_count_bound
    {C₀ η D : ℝ} (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hD : 0 < D) :
    ∃ q > 0, ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P],
      ∀ (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)),
      iIndepFun (fun i => (E i).indicator (fun _ => (1 : ℝ))) P →
      ∀ (S : Finset ι) (T : ℝ), 0 ≤ T → (S.card : ℝ) ≤ C₀ * T →
      (∀ i ∈ S, P.real (E i) ≤ q) →
      P.real {ω | η * T ≤ ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω} ≤ Real.exp (-(D * T)) := by
  let θ := (D + 1) / η
  let q := 1 / ((C₀ + 1) * Real.exp θ)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hCoeff : (Real.exp θ - 1) * C₀ * q ≤ 1 := by
    have hExp : 0 < Real.exp θ := Real.exp_pos θ
    have hId : (Real.exp θ - 1) * C₀ * q = ((Real.exp θ - 1) * C₀) / ((C₀ + 1) * Real.exp θ) := by
      dsimp only [q]
      ring
    rw [hId]
    exact (div_le_one (show 0 < (C₀ + 1) * Real.exp θ by positivity)).mpr (by nlinarith only [hC₀, hExp])
  refine ⟨q, hq, ?_⟩
  intro Ω ι _ P _ E hE hInd S T hT hCard hSmall
  let X (ω : Ω) := ∑ i ∈ S, (E i).indicator (fun _ => (1 : ℝ)) ω
  have hInput := independent_event_count_exponential_bound E hE hInd S θ
  have hI : Integrable (fun ω => Real.exp (θ * X ω)) P := hInput.1
  have hMGF : mgf X P θ ≤ Real.exp ((Real.exp θ - 1) * ∑ i ∈ S, P.real (E i)) := hInput.2
  have hSum : (∑ i ∈ S, P.real (E i)) ≤ C₀ * T * q := by
    calc
      _ ≤ ∑ _i ∈ S, q := sum_le_sum (fun i hi => hSmall i hi)
      _ = (S.card : ℝ) * q := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hq.le
  have hBudget : (Real.exp θ - 1) * (∑ i ∈ S, P.real (E i)) ≤ T := by
    have he : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ.le)
    have hh := mul_le_mul_of_nonneg_left hSum he
    have hc := mul_le_mul_of_nonneg_right hCoeff hT
    nlinarith only [hh, hc]
  have hTail := measure_ge_le_exp_mul_mgf (X := X) (η * T) hθ.le hI
  calc
    _ ≤ Real.exp (-θ * (η * T)) * mgf X P θ := hTail
    _ ≤ Real.exp (-θ * (η * T)) * Real.exp ((Real.exp θ - 1) * ∑ i ∈ S, P.real (E i)) :=
      mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le
    _ ≤ Real.exp (-(D * T)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hTheta : θ * η = D + 1 := div_mul_cancel₀ _ hη.ne'
      have hThetaT := congrArg (fun z : ℝ => z * T) hTheta
      nlinarith only [hBudget, hThetaT]

theorem independent_logarithmic_amplitude_budget
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : ι → Ω → ℝ) (hW : ∀ i, Measurable (W i)) (hInd : iIndepFun W P)
    {C C₀ D : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hD : 0 < D)
    (hExp : ∀ i, Integrable (fun ω => Real.exp (W i ω)) P)
    (hMGF : ∀ i, mgf (W i) P 1 ≤ C) :
    ∃ B > 0, B = D + (C - 1) * C₀ ∧ ∀ (S : Finset ι) (T : ℝ), 0 ≤ T → (S.card : ℝ) ≤ C₀ * T →
      P.real {ω | B * T ≤ ∑ i ∈ S, W i ω} ≤ Real.exp (-(D * T)) := by
  let B := D + (C - 1) * C₀
  have hCm : 0 ≤ C - 1 := sub_nonneg.mpr hC
  have hB : 0 < B := add_pos_of_pos_of_nonneg hD (mul_nonneg hCm hC₀)
  refine ⟨B, hB, rfl, ?_⟩
  intro S T hT hCard
  let X (ω : Ω) := ∑ i ∈ S, W i ω
  have hInput := independent_exponential_budget hInd hW S 1 (fun _ => C - 1)
    (fun i _ => by simpa only [one_mul] using hExp i)
    (fun i _ => by simpa only [add_sub_cancel] using hMGF i)
  have hI : Integrable (fun ω => Real.exp (1 * X ω)) P := hInput.1
  have hM : mgf X P 1 ≤ Real.exp ((C - 1) * C₀ * T) := by
    apply hInput.2.trans
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hCard hCm
    simpa only [sum_const, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hh
  have hTail := measure_ge_le_exp_mul_mgf (X := X) (B * T) (by norm_num : (0 : ℝ) ≤ 1) hI
  calc
    _ ≤ Real.exp (-(B * T)) * mgf X P 1 := by simpa only [neg_one_mul] using hTail
    _ ≤ Real.exp (-(B * T)) * Real.exp ((C - 1) * C₀ * T) := mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [B]; ring

end KacSecondMomentLimitSet
