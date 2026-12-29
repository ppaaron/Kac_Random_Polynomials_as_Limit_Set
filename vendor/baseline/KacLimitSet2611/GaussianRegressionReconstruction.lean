import KacLimitSet2611.GaussianRegressionLaw

/-! The joint law of the observations and original path is reconstructed from
the observation law and the independent residual law. The correction vanishes
at the zero observation vector. -/

open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem exists_sechRegressionCorrection (s : List ℝ) (u : ℝ) :
    ∃ B : ({v : ℝ // v ∈ s} → ℝ) → ℝ, Measurable B ∧ B 0 = 0 ∧
      ∀ F : ℝ → ℝ, sechRegressionResidual s F u + B (fun v => F v.val) = F u := by
  induction s generalizing u with
  | nil => exact ⟨fun _ => 0, measurable_const, rfl, fun F => add_zero (F u)⟩
  | cons a s ih =>
    obtain ⟨Bu,hmBu,h0Bu,hBu⟩ := ih u
    obtain ⟨Ba,hmBa,h0Ba,hBa⟩ := ih a
    let restr (y : {v : ℝ // v ∈ a :: s} → ℝ) (v : {v : ℝ // v ∈ s}) : ℝ :=
      y ⟨v.val, List.mem_cons.mpr (Or.inr v.property)⟩
    let i : {v : ℝ // v ∈ a :: s} := ⟨a, List.mem_cons.mpr (Or.inl rfl)⟩
    let B : ({v : ℝ // v ∈ a :: s} → ℝ) → ℝ := fun y =>
      Bu (restr y) + sechRegressionCoefficient s a u * (y i - Ba (restr y))
    have hr : Measurable restr := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    refine ⟨B, (hmBu.comp hr).add (measurable_const.mul
      ((measurable_pi_apply i).sub (hmBa.comp hr))), ?_, ?_⟩
    · change Bu 0 + sechRegressionCoefficient s a u * (0 - Ba 0) = 0
      rw [h0Bu, h0Ba, sub_zero, mul_zero, add_zero]
    · intro F
      have hF : F a - Ba (fun v => F v.val) = sechRegressionResidual s F a := by
        linarith [hBa F]
      change sechRegressionResidual (a :: s) F u +
        (Bu (fun v => F v.val) + sechRegressionCoefficient s a u *
          (F a - Ba (fun v => F v.val))) = F u
      rw [hF, sechRegressionResidual_cons, smul_eq_mul]
      linarith [hBu F]

noncomputable def gaussianRegressionCorrection (s : List ℝ)
    (y : {v : ℝ // v ∈ s} → ℝ) (u : ℝ) : ℝ :=
  (exists_sechRegressionCorrection s u).choose y

theorem measurable_gaussianRegressionCorrection (s : List ℝ) (u : ℝ) :
    Measurable (fun y => gaussianRegressionCorrection s y u) :=
  (exists_sechRegressionCorrection s u).choose_spec.1

theorem gaussianRegressionCorrection_zero (s : List ℝ) (u : ℝ) :
    gaussianRegressionCorrection s 0 u = 0 :=
  (exists_sechRegressionCorrection s u).choose_spec.2.1

theorem gaussianRegression_reconstruct (s : List ℝ) (u : ℝ) (ω : ℕ → ℝ) :
    gaussianRegression s u ω +
      gaussianRegressionCorrection s (fun v => gaussianRegularProcess v.val ω) u =
      gaussianRegularProcess u ω :=
  (exists_sechRegressionCorrection s u).choose_spec.2.2 (fun t => gaussianRegularProcess t ω)

noncomputable def gaussianRegressionRebuild (s : List ℝ)
    (p : ({v : ℝ // v ∈ s} → ℝ) × (ℝ → ℝ)) : ({v : ℝ // v ∈ s} → ℝ) × (ℝ → ℝ) :=
  (p.1, fun u => p.2 u + gaussianRegressionCorrection s p.1 u)

theorem measurable_gaussianRegressionRebuild (s : List ℝ) : Measurable (gaussianRegressionRebuild s) := by
  apply measurable_fst.prodMk
  apply measurable_pi_lambda
  intro u
  exact ((measurable_pi_apply u).comp measurable_snd).add
    ((measurable_gaussianRegressionCorrection s u).comp measurable_fst)

theorem gaussianRegression_joint_product_law (s : List ℝ) (hs : s.Nodup) :
    gaussianCoefficientMeasure.map (fun ω =>
      ((fun v : {v : ℝ // v ∈ s} => gaussianRegularProcess v.val ω),
        (fun u => gaussianRegularProcess u ω))) =
      ((gaussianCoefficientMeasure.map (fun ω (v : {v : ℝ // v ∈ s}) => gaussianRegularProcess v.val ω)).prod
        (gaussianCoefficientMeasure.map (fun ω u =>
          sechRegressionFactor s u * gaussianRegularProcess u ω))).map
        (gaussianRegressionRebuild s) := by
  let Y (ω : ℕ → ℝ) (v : {v : ℝ // v ∈ s}) := gaussianRegularProcess v.val ω
  let R (ω : ℕ → ℝ) (u : ℝ) := gaussianRegression s u ω
  have hmY : Measurable Y := measurable_pi_lambda _ (fun v => measurable_gaussianRegularProcess v.val)
  have hmR : Measurable R := measurable_pi_lambda _ (measurable_gaussianRegression s)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hmY.aemeasurable hmR.aemeasurable).mp
    (gaussianRegression_independent_observations s hs).symm
  change _ = ((gaussianCoefficientMeasure.map Y).prod _).map _
  rw [← gaussianRegression_map_eq_factored s hs]
  change _ = ((gaussianCoefficientMeasure.map Y).prod (gaussianCoefficientMeasure.map R)).map _
  rw [← hprod, Measure.map_map (measurable_gaussianRegressionRebuild s) (hmY.prodMk hmR)]
  apply congrArg (fun f => gaussianCoefficientMeasure.map f)
  funext ω
  exact Prod.ext rfl (funext (fun u => (gaussianRegression_reconstruct s u ω).symm))

end KacLimitSet2611
