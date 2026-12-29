import KacLimitSet2611.GaussianRestartCount

/-! A threshold event on a central window of the later degree can be
separated from any measurable event on the earlier degree's path, up
to the probability of a count discrepancy under the restart. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KacLimitSet2611

theorem exists_gaussianDegree_joint_count_restart_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (h : ℕ) {a b : ℝ}, a < b →
      ∀ T : ℝ, (∀ t ∈ Icc a b, |t| ≤ T) → ∀ (k : ℕ) {A : Set (ℝ → ℝ)}, MeasurableSet A →
      gaussianBilateralMeasure.real {ω | (fun t => gaussianDegreeProcess n t ω) ∈ A ∧
        k ≤ gaussianDegreeIntervalZeroCount (n+(h:ℤ)) a b ω} ≤
        gaussianBilateralMeasure.real {ω | (fun t => gaussianDegreeProcess n t ω) ∈ A} *
          gaussianCoefficientMeasure.real {ω | k ≤ gaussianIntervalZeroCount a b ω} +
          C*(1+(b-a)^2)*Real.exp (-(h:ℝ)*Real.exp (-2*T)/3) := by
  obtain ⟨C,hC,herr⟩ := exists_gaussianDegreeRestart_count_exp_bound
  refine ⟨C,hC,?_⟩
  intro n h a b hab T hT k A hA
  let μ := gaussianProductMeasure (ℤ ⊕ ℕ)
  let P := reindexCoefficients (Sum.inl : ℤ → ℤ ⊕ ℕ)
  let I := reindexCoefficients (degreeRestartIndex n h)
  let X (ω : ℤ → ℝ) (t : ℝ) := gaussianDegreeProcess n t ω
  let N := gaussianDegreeIntervalZeroCount (n+(h:ℤ)) a b
  let Z := gaussianIntervalZeroCount a b
  let B := Ici k
  have hP : MeasurePreserving P μ gaussianBilateralMeasure :=
    ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _ Sum.inl_injective⟩
  have hI : MeasurePreserving I μ gaussianCoefficientMeasure :=
    ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _
      (degreeRestartIndex_injective n h)⟩
  have hX : Measurable X := measurable_pi_lambda _ (fun t =>
    (measurable_gaussianRegularProcess t).comp (measurable_gaussianBackwardCoefficients n))
  have hN : Measurable N := measurable_gaussianDegreeIntervalZeroCount _ _ _
  have hZ : Measurable Z := measurable_gaussianIntervalZeroCount _ _
  have hB : MeasurableSet B := measurableSet_Ici
  have hind : IndepFun (X ∘ P) (Z ∘ I) μ :=
    (indepFun_gaussianProduct_reindex_of_disjoint _ _ (degreePastIndex_disjoint_restart n h)).comp
      (measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess t)) hZ
  let A₁ := (X ∘ P) ⁻¹' A
  let B₁ := (N ∘ P) ⁻¹' B
  let B₂ := (Z ∘ I) ⁻¹' B
  let E := {ω | N (P ω) ≠ Z (I ω)}
  have hsub : A₁ ∩ B₁ ⊆ (A₁ ∩ B₂) ∪ E := by
    rintro ω ⟨hω,hb⟩
    by_cases he : N (P ω) = Z (I ω)
    · exact Or.inl ⟨hω,show k ≤ Z (I ω) from he ▸ hb⟩
    · exact Or.inr he
  have hprod : μ.real (A₁∩B₂) = μ.real A₁ * μ.real B₂ := by
    change (μ ((X ∘ P) ⁻¹' A ∩ (Z ∘ I) ⁻¹' B)).toReal = _
    rw [hind.measure_inter_preimage_eq_mul _ _ hA hB, ENNReal.toReal_mul]
    rfl
  have hj : μ.real (A₁∩B₁) =
      gaussianBilateralMeasure.real {ω | X ω ∈ A ∧ k ≤ N ω} := by
    change μ.real (P ⁻¹' (X ⁻¹' A ∩ N ⁻¹' B)) = _
    exact hP.measureReal_preimage ((hX hA).inter (hN hB)).nullMeasurableSet
  have h₁ : μ.real A₁ = gaussianBilateralMeasure.real {ω | X ω ∈ A} :=
    hP.measureReal_preimage (hX hA).nullMeasurableSet
  have h₂ : μ.real B₂ = gaussianCoefficientMeasure.real {ω | k ≤ Z ω} :=
    hI.measureReal_preimage (hZ hB).nullMeasurableSet
  change gaussianBilateralMeasure.real {ω | X ω ∈ A ∧ k ≤ N ω} ≤
    gaussianBilateralMeasure.real {ω | X ω ∈ A}*gaussianCoefficientMeasure.real {ω | k ≤ Z ω} + _
  rw [← hj, ← h₁, ← h₂, ← hprod]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (herr n h hab T hT)))

theorem exists_gaussianDegree_central_count_restart_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (h : ℕ) (w : ℝ), 0 < h → w < Real.log h →
      ∀ (k : ℕ) {A : Set (ℝ → ℝ)}, MeasurableSet A →
      let τ := Real.log (h:ℝ)-w
      gaussianBilateralMeasure.real {ω | (fun t => gaussianDegreeProcess n t ω) ∈ A ∧
        k ≤ gaussianDegreeIntervalZeroCount (n+(h:ℤ)) (-(τ/2)) (τ/2) ω} ≤
        gaussianBilateralMeasure.real {ω | (fun t => gaussianDegreeProcess n t ω) ∈ A} *
          gaussianCoefficientMeasure.real {ω | k ≤ gaussianIntervalZeroCount 0 τ ω} +
          C*(1+τ^2)*Real.exp (-(Real.exp w)/3) := by
  obtain ⟨C,hC,hb⟩ := exists_gaussianDegree_joint_count_restart_bound
  refine ⟨C,hC,?_⟩
  intro n h w hh hw k A hA
  let τ := Real.log (h:ℝ)-w
  have ht : 0 < τ := sub_pos.mpr hw
  have hab : -(τ/2) < τ/2 := by linarith
  have hup := hb n h hab (τ/2) (fun _ ht => abs_le.mpr ht) k hA
  have hlen : τ/2 - -(τ/2) = τ := by ring
  have hq := congrArg (fun μ : Measure ℕ => μ.real (Ici k))
    (gaussianIntervalZeroCount_map_eq_length hab)
  dsimp only at hq
  rw [map_measureReal_apply (measurable_gaussianIntervalZeroCount _ _) measurableSet_Ici,
    map_measureReal_apply (measurable_gaussianIntervalZeroCount _ _) measurableSet_Ici, hlen] at hq
  rw [show {ω | k ≤ gaussianIntervalZeroCount (-(τ/2)) (τ/2) ω} =
    gaussianIntervalZeroCount (-(τ/2)) (τ/2) ⁻¹' Ici k from rfl, hq, hlen] at hup
  have hex : -(h:ℝ)*Real.exp (-2*(τ/2))/3 = -(Real.exp w)/3 := by
    have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
    rw [show -2*(τ/2) = w-Real.log (h:ℝ) by dsimp only [τ]; ring,
      Real.exp_sub, Real.exp_log hh']
    field_simp
  rw [hex] at hup
  exact hup

end KacLimitSet2611
