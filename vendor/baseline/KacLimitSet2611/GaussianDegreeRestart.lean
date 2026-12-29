import KacLimitSet2611.GaussianDegreeShift
import KacLimitSet2611.GaussianProductCoordinates

/-! The Gaussian replacement used to compare two degrees. The replacement
keeps the new coefficients and draws the earlier coefficients independently. -/

open MeasureTheory ProbabilityTheory Set Filter

namespace KacLimitSet2611

def degreePastIndex (n : ℤ) (j : ℕ) : ℤ ⊕ ℕ := Sum.inl (n-(j:ℤ))

def degreeRestartIndex (n : ℤ) (h j : ℕ) : ℤ ⊕ ℕ :=
  if j < h then Sum.inl (n+(h:ℤ)-(j:ℤ)) else Sum.inr (j-h)

theorem degreePastIndex_injective (n : ℤ) : Function.Injective (degreePastIndex n) := by
  intro i j h
  have he := Sum.inl.inj h
  omega

theorem degreeRestartIndex_injective (n : ℤ) (h : ℕ) :
    Function.Injective (degreeRestartIndex n h) := by
  intro i j he
  unfold degreeRestartIndex at he
  split_ifs at he with hi hj
  · have hh := Sum.inl.inj he
    omega
  · have hh := Sum.inr.inj he
    omega

theorem degreePastIndex_disjoint_restart (n : ℤ) (h : ℕ) :
    Disjoint (range (degreePastIndex n)) (range (degreeRestartIndex n h)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  simp only [degreePastIndex, degreeRestartIndex] at hj
  split_ifs at hj with hlt
  · have hh := Sum.inl.inj hj
    omega

noncomputable def gaussianDegreeRestart (n : ℤ) (h : ℕ) (ω : (ℤ ⊕ ℕ) → ℝ) (t : ℝ) : ℝ :=
  gaussianRegularProcess t (reindexCoefficients (degreeRestartIndex n h) ω)

theorem gaussianDegreeRestart_identDistrib (n : ℤ) (h : ℕ) :
    IdentDistrib (gaussianDegreeRestart n h) (fun ω t => gaussianRegularProcess t ω)
      (gaussianProductMeasure (ℤ ⊕ ℕ)) gaussianCoefficientMeasure := by
  have hP : Measurable (fun (ω : ℕ → ℝ) t => gaussianRegularProcess t ω) :=
    measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess t)
  have hf := measurable_reindexCoefficients (degreeRestartIndex n h)
  refine ⟨(hP.comp hf).aemeasurable,hP.aemeasurable,?_⟩
  change (gaussianProductMeasure (ℤ ⊕ ℕ)).map ((fun ω t => gaussianRegularProcess t ω) ∘
    reindexCoefficients (degreeRestartIndex n h)) = _
  rw [← Measure.map_map hP hf, gaussianProductMeasure_map_reindex _ (degreeRestartIndex_injective n h)]
  rfl

theorem gaussianDegreeRestart_indep_past (n : ℤ) (h : ℕ) :
    IndepFun (fun (ω : (ℤ ⊕ ℕ) → ℝ) t => gaussianDegreeProcess n t (fun j => ω (Sum.inl j)))
      (gaussianDegreeRestart n h) (gaussianProductMeasure (ℤ ⊕ ℕ)) := by
  have hf : Measurable (fun (η : ℕ → ℝ) t => gaussianRegularProcess t η) :=
    measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess t)
  exact (indepFun_gaussianProduct_reindex_of_disjoint _ _ (degreePastIndex_disjoint_restart n h)).comp hf hf

theorem gaussianDegreeRestart_difference_ae :
    ∀ᵐ ω ∂gaussianProductMeasure (ℤ ⊕ ℕ), ∀ (n : ℤ) (h : ℕ) (t : ℝ),
      gaussianDegreeProcess (n+(h:ℤ)) t (reindexCoefficients Sum.inl ω) -
        gaussianDegreeRestart n h ω t =
        (Real.tanh t)^h*(gaussianDegreeProcess n t (reindexCoefficients Sum.inl ω) -
          gaussianRegularProcess t (reindexCoefficients Sum.inr ω)) := by
  let μ := gaussianProductMeasure (ℤ ⊕ ℕ)
  let P := reindexCoefficients (Sum.inl : ℤ → ℤ ⊕ ℕ)
  let F := reindexCoefficients (Sum.inr : ℕ → ℤ ⊕ ℕ)
  have hP : ∀ᵐ ω ∂μ, ∀ (n : ℤ) (h : ℕ) (t : ℝ),
      gaussianDegreeProcess (n+(h:ℤ)) t (P ω) =
        (Real.tanh t)^h * gaussianDegreeProcess n t (P ω) +
          (Real.cosh t)⁻¹ * ∑ j ∈ Finset.range h,
            (P ω) (n+(h:ℤ)-(j:ℤ))*(Real.tanh t)^j := by
    have hmap : μ.map P = gaussianBilateralMeasure :=
      gaussianProductMeasure_map_reindex _ Sum.inl_injective
    exact ae_of_ae_map (measurable_reindexCoefficients Sum.inl).aemeasurable
      (hmap.symm ▸ gaussianDegree_shift_expansion_ae)
  have hF : ∀ᵐ ω ∂μ, ∀ t : ℝ,
      gaussianRegularProcess t (F ω) = (Real.cosh t)⁻¹ * gaussianPowerSeries (F ω) (Real.tanh t) := by
    have hmap : μ.map F = gaussianCoefficientMeasure :=
      gaussianProductMeasure_map_reindex _ Sum.inr_injective
    exact ae_of_ae_map (measurable_reindexCoefficients Sum.inr).aemeasurable
      (hmap.symm ▸ gaussianRegularProcess_powerSeries_ae)
  have hR : ∀ᵐ ω ∂μ, ∀ (n : ℤ) (h : ℕ) (t : ℝ),
      gaussianDegreeRestart n h ω t = (Real.cosh t)⁻¹ *
        gaussianPowerSeries (reindexCoefficients (degreeRestartIndex n h) ω) (Real.tanh t) ∧
      Summable (fun j => reindexCoefficients (degreeRestartIndex n h) ω j*(Real.tanh t)^j) := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro h
    let B := reindexCoefficients (degreeRestartIndex n h)
    have hmap : μ.map B = gaussianCoefficientMeasure :=
      gaussianProductMeasure_map_reindex _ (degreeRestartIndex_injective n h)
    have ha : ∀ᵐ η ∂μ.map B, ∀ t : ℝ,
        gaussianRegularProcess t η = (Real.cosh t)⁻¹ * gaussianPowerSeries η (Real.tanh t) ∧
          Summable (fun j => η j*(Real.tanh t)^j) := by
      rw [hmap]
      filter_upwards [gaussianRegularProcess_powerSeries_ae,gaussianPowerSeries_absolute_ae] with η he hs
      exact fun t => ⟨he t,(hs (Real.tanh t) (Real.abs_tanh_lt_one t)).of_norm⟩
    exact ae_of_ae_map (measurable_reindexCoefficients _).aemeasurable ha
  filter_upwards [hP,hF,hR] with ω hp hf hr
  intro n h t
  change gaussianDegreeProcess (n+(h:ℤ)) t (P ω) - gaussianDegreeRestart n h ω t =
      (Real.tanh t)^h*(gaussianDegreeProcess n t (P ω) - gaussianRegularProcess t (F ω))
  rw [hp n h t, (hr n h t).1, hf t]
  unfold gaussianPowerSeries
  rw [← (hr n h t).2.sum_add_tsum_nat_add h]
  have he (j : ℕ) (hj : j ∈ Finset.range h) :
    reindexCoefficients (degreeRestartIndex n h) ω j = (P ω) (n+(h:ℤ)-(j:ℤ)) := by
    simp [degreeRestartIndex, reindexCoefficients, P, Finset.mem_range.mp hj]
  have hsum : (∑ j ∈ Finset.range h,
      reindexCoefficients (degreeRestartIndex n h) ω j*(Real.tanh t)^j) =
    ∑ j ∈ Finset.range h, (P ω) (n+(h:ℤ)-(j:ℤ))*(Real.tanh t)^j :=
    Finset.sum_congr rfl (fun j hj => by rw [he j hj])
  have htail : (fun j : ℕ => reindexCoefficients (degreeRestartIndex n h) ω (j+h)*(Real.tanh t)^(j+h)) =
      fun j => (Real.tanh t)^h*((F ω) j*(Real.tanh t)^j) := by
    funext j
    simp only [degreeRestartIndex, reindexCoefficients, F, Nat.not_lt.mpr (Nat.le_add_left _ _),
      if_false, Nat.add_sub_cancel, pow_add]
    ring
  rw [hsum,htail,tsum_mul_left]
  ring

end KacLimitSet2611
