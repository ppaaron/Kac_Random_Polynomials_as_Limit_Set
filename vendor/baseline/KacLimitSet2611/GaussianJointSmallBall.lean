import KacLimitSet2611.GaussianRegressionLaw
import KacLimitSet2611.GaussianSmallBall

/-! Box probabilities of order `ε^k` for each list of `k` distinct sites. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KacLimitSet2611

private theorem regressionResidual_abs_bound (s : List ℝ) (u : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : ℝ → ℝ) (ε : ℝ), 0 ≤ ε → |F u| ≤ ε →
      (∀ v ∈ s, |F v| ≤ ε) → |sechRegressionResidual s F u| ≤ D * ε := by
  induction s generalizing u with
  | nil =>
    exact ⟨1, zero_le_one, fun F ε _ hu _ => by simpa [sechRegressionResidual] using hu⟩
  | cons a s ih =>
    obtain ⟨Du, hDu, hu⟩ := ih u
    obtain ⟨Da, hDa, ha⟩ := ih a
    refine ⟨Du + |sechRegressionCoefficient s a u| * Da, by positivity, ?_⟩
    intro F ε hε hFu hFs
    have ht : ∀ v ∈ s, |F v| ≤ ε := fun v hv => hFs v (List.mem_cons_of_mem _ hv)
    rw [sechRegressionResidual_cons, smul_eq_mul]
    calc
      _ ≤ |sechRegressionResidual s F u| +
          |sechRegressionCoefficient s a u * sechRegressionResidual s F a| := abs_sub _ _
      _ ≤ Du * ε + |sechRegressionCoefficient s a u| * (Da * ε) := by
        rw [abs_mul]
        exact add_le_add (hu F ε hε hFu ht) (mul_le_mul_of_nonneg_left
          (ha F ε hε (hFs a List.mem_cons_self) ht) (abs_nonneg _))
      _ = _ := by ring

private theorem gaussianRegression_smallBall (s : List ℝ) (hs : s.Nodup)
    (a : ℝ) (ha : a ∉ s) (δ : ℝ) (hδ : 0 ≤ δ) :
    gaussianCoefficientMeasure (gaussianRegression s a ⁻¹' Icc (-δ) δ) ≤
      ENNReal.ofReal ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
        (δ / |sechRegressionFactor s a|)) := by
  let sball : Set (ℝ → ℝ) := (fun f => f a) ⁻¹' Icc (-δ) δ
  have hm : MeasurableSet sball := (measurable_pi_apply a) measurableSet_Icc
  have h := congrArg (fun μ : Measure (ℝ → ℝ) => μ sball)
    (gaussianRegression_map_eq_factored s hs)
  dsimp only at h
  rw [Measure.map_apply (measurable_pi_lambda _ (measurable_gaussianRegression s)) hm,
    Measure.map_apply (measurable_pi_lambda _ (fun u =>
      measurable_const.mul (measurable_gaussianRegularProcess u))) hm] at h
  change gaussianCoefficientMeasure (gaussianRegression s a ⁻¹' Icc (-δ) δ) =
    gaussianCoefficientMeasure ((fun ω => sechRegressionFactor s a *
      gaussianRegularProcess a ω) ⁻¹' Icc (-δ) δ) at h
  have hB : 0 < |sechRegressionFactor s a| := abs_pos.mpr (sechRegressionFactor_ne_zero ha)
  have hpre : (fun ω => sechRegressionFactor s a * gaussianRegularProcess a ω) ⁻¹' Icc (-δ) δ =
      {ω | |gaussianRegularProcess a ω| ≤ δ / |sechRegressionFactor s a|} := by
    ext ω
    change (-δ ≤ sechRegressionFactor s a * gaussianRegularProcess a ω ∧
      sechRegressionFactor s a * gaussianRegularProcess a ω ≤ δ) ↔
        |gaussianRegularProcess a ω| ≤ δ / |sechRegressionFactor s a|
    rw [← abs_le, abs_mul, le_div_iff₀ hB, mul_comm]
  rw [h, hpre]
  exact gaussianRegularProcess_smallBall a _ (div_nonneg hδ hB.le)

theorem gaussianRegularProcess_joint_smallBall (s : List ℝ) (hs : s.Nodup) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε →
      gaussianCoefficientMeasure {ω | ∀ v ∈ s, |gaussianRegularProcess v ω| ≤ ε} ≤
        ENNReal.ofReal (C * ε^s.length) := by
  induction s with
  | nil =>
    refine ⟨1, zero_le_one, fun ε _ => ?_⟩
    simp
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hs
    obtain ⟨C, hC, hbox⟩ := ih hs
    obtain ⟨D, hD, hreg⟩ := regressionResidual_abs_bound s a
    let K := (2 * (Real.sqrt (2 * Real.pi))⁻¹) * (D / |sechRegressionFactor s a|)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨K*C, mul_nonneg hK hC, fun ε hε => ?_⟩
    let obs : (ℕ → ℝ) → ({v : ℝ // v ∈ s} → ℝ) :=
      fun ω v => gaussianRegularProcess v.val ω
    let box : Set ({v : ℝ // v ∈ s} → ℝ) := univ.pi (fun _ => Icc (-ε) ε)
    have hpre : obs ⁻¹' box = {ω | ∀ v ∈ s, |gaussianRegularProcess v ω| ≤ ε} := by
      ext ω
      simp only [obs, box, mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc, mem_setOf_eq]
      exact ⟨fun h v hv => abs_le.mpr (h ⟨v, hv⟩), fun h v => abs_le.mp (h v.val v.property)⟩
    letI : Countable {v : ℝ // v ∈ s} := s.finite_toSet.countable
    have hm : MeasurableSet box :=
      (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _ => measurableSet_Icc))
    let interval := Icc (-(D*ε)) (D*ε)
    have hind : IndepFun (gaussianRegression s a) obs gaussianCoefficientMeasure :=
      (gaussianRegression_independent_observations s hs).comp (measurable_pi_apply a) measurable_id
    have hsub : {ω | ∀ v ∈ a :: s, |gaussianRegularProcess v ω| ≤ ε} ⊆
        gaussianRegression s a ⁻¹' interval ∩ obs ⁻¹' box := by
      intro ω hω
      have hω' : ∀ v ∈ a :: s, |gaussianRegularProcess v ω| ≤ ε := hω
      have ht : ∀ v ∈ s, |gaussianRegularProcess v ω| ≤ ε :=
        fun v hv => hω' v (List.mem_cons_of_mem _ hv)
      refine ⟨abs_le.mp ?_, ?_⟩
      · exact hreg _ ε hε (hω' a List.mem_cons_self) ht
      · rwa [hpre]
    have hsingle : gaussianCoefficientMeasure (gaussianRegression s a ⁻¹' interval) ≤
        ENNReal.ofReal (K * ε) := by
      dsimp only [interval, K]
      convert gaussianRegression_smallBall s hs a ha (D*ε) (mul_nonneg hD hε) using 2
      ring
    calc
      _ ≤ gaussianCoefficientMeasure (gaussianRegression s a ⁻¹' interval ∩ obs ⁻¹' box) :=
        measure_mono hsub
      _ = gaussianCoefficientMeasure (gaussianRegression s a ⁻¹' interval) *
          gaussianCoefficientMeasure (obs ⁻¹' box) :=
        hind.measure_inter_preimage_eq_mul _ _ measurableSet_Icc hm
      _ ≤ ENNReal.ofReal (K * ε) * ENNReal.ofReal (C * ε^s.length) := by
        rw [hpre]
        exact mul_le_mul' hsingle (hbox ε hε)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hK hε), List.length_cons, pow_succ]
        congr 1
        ring

end KacLimitSet2611
