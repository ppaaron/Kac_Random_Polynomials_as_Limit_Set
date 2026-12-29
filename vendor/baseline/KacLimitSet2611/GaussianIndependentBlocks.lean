import KacLimitSet2611.GaussianRestartCount
import Mathlib.Probability.ProductMeasure

/-! A separate replacement tail for each block gives independent
bilateral Gaussian coefficient families. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem iIndepFun_gaussianProduct_reindex_groups {ι κ α : Type*}
    (f : κ × α → ι) (hf : Function.Injective f) :
    iIndepFun (fun b => reindexCoefficients (fun i => f (b,i))) (gaussianProductMeasure ι) := by
  let μ := gaussianProductMeasure ι
  let g := reindexCoefficients f
  let c := MeasurableEquiv.curry κ α ℝ
  have hm (b : κ) : Measurable (reindexCoefficients (fun i => f (b,i))) :=
    measurable_reindexCoefficients _
  have hμ (b : κ) : μ.map (reindexCoefficients (fun i => f (b,i))) =
      gaussianProductMeasure α :=
    gaussianProductMeasure_map_reindex _ (fun _ _ he => congrArg Prod.snd (hf he))
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr
  change μ.map (c ∘ g) = Measure.infinitePi
    (fun b => μ.map (reindexCoefficients (fun i => f (b,i))))
  rw [← Measure.map_map c.measurable (measurable_reindexCoefficients f),
    gaussianProductMeasure_map_reindex f hf]
  simp_rw [hμ]
  exact Measure.infinitePi_map_curry (fun (_ : κ) (_ : α) => gaussianReal 0 1)

def gaussianDegreeBlockIndex (a b : ℕ → ℤ) (p : ℕ × ℤ) : ℤ ⊕ (ℕ × ℤ) :=
  if a p.1 < p.2 ∧ p.2 ≤ b p.1 then Sum.inl p.2 else Sum.inr p

def gaussianDegreeBlockCoefficients (a b : ℕ → ℤ) (j : ℕ)
    (ω : (ℤ ⊕ (ℕ × ℤ)) → ℝ) : ℤ → ℝ :=
  reindexCoefficients (fun k => gaussianDegreeBlockIndex a b (j,k)) ω

private theorem gaussianDegreeBlockIndex_fixed_injective (a b : ℕ → ℤ) (j : ℕ) :
    Function.Injective (fun k => gaussianDegreeBlockIndex a b (j,k)) := by
  intro k k' h
  unfold gaussianDegreeBlockIndex at h
  dsimp only at h
  split_ifs at h
  · exact Sum.inl.inj h
  · exact congrArg Prod.snd (Sum.inr.inj h)

theorem gaussianDegreeBlockCoefficients_preserving (a b : ℕ → ℤ) (j : ℕ) :
    MeasurePreserving (gaussianDegreeBlockCoefficients a b j)
      (gaussianProductMeasure (ℤ ⊕ (ℕ × ℤ))) gaussianBilateralMeasure :=
  ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _
    (gaussianDegreeBlockIndex_fixed_injective a b j)⟩

theorem gaussianDegreeBlockCoefficients_indep (a b : ℕ → ℤ)
    (hd : Pairwise (fun j k => Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))) :
    iIndepFun (gaussianDegreeBlockCoefficients a b) (gaussianProductMeasure (ℤ ⊕ (ℕ × ℤ))) := by
  apply iIndepFun_gaussianProduct_reindex_groups (gaussianDegreeBlockIndex a b)
  rintro ⟨j,k⟩ ⟨j',k'⟩ he
  unfold gaussianDegreeBlockIndex at he
  dsimp only at he
  split_ifs at he with hk hk'
  · have e := Sum.inl.inj he
    subst k'
    by_cases hj : j=j'
    · subst j'
      rfl
    · exact ((disjoint_left.mp (hd hj)) hk hk').elim
  · exact Sum.inr.inj he

private def blockRestartProjectionIndex (a : ℤ) (j : ℕ) : (ℤ ⊕ ℕ) → ℤ ⊕ (ℕ × ℤ) :=
  Sum.elim Sum.inl (fun k => Sum.inr (j,a-(k:ℤ)))

private theorem blockRestartProjectionIndex_injective (a : ℤ) (j : ℕ) :
    Function.Injective (blockRestartProjectionIndex a j) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · contradiction
  · contradiction
  · have he := congrArg Prod.snd (Sum.inr.inj h)
    change a-(x:ℤ) = a-(y:ℤ) at he
    have hx : x=y := by omega
    exact congrArg Sum.inr hx

private theorem gaussianBackwardCoefficients_block_eq_restart (a b : ℕ → ℤ) (j h : ℕ)
    (hvalid : a j+(h:ℤ) ≤ b j) (ω : (ℤ ⊕ (ℕ × ℤ)) → ℝ) :
    gaussianBackwardCoefficients (a j+(h:ℤ)) (gaussianDegreeBlockCoefficients a b j ω) =
      reindexCoefficients (degreeRestartIndex (a j) h)
        (reindexCoefficients (blockRestartProjectionIndex (a j) j) ω) := by
  funext k
  unfold gaussianBackwardCoefficients gaussianDegreeBlockCoefficients reindexCoefficients
    gaussianDegreeBlockIndex degreeRestartIndex blockRestartProjectionIndex
  dsimp only
  by_cases hk : k<h
  · rw [if_pos hk,if_pos (show a j < a j+(h:ℤ)-(k:ℤ) ∧
      a j+(h:ℤ)-(k:ℤ) ≤ b j by omega)]
    rfl
  · rw [if_neg hk,if_neg (show ¬(a j < a j+(h:ℤ)-(k:ℤ) ∧
      a j+(h:ℤ)-(k:ℤ) ≤ b j) by omega)]
    dsimp only [Sum.elim_inr]
    rw [Nat.cast_sub (le_of_not_gt hk)]
    rw [show a j+(h:ℤ)-(k:ℤ) = a j-((k:ℤ)-(h:ℤ)) by ring]

theorem exists_gaussianDegreeBlock_count_comparison_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℕ → ℤ) (j h : ℕ), s j+(h:ℤ) ≤ t j →
      ∀ {a b : ℝ}, a < b → ∀ T : ℝ, (∀ x ∈ Icc a b, |x| ≤ T) →
      (gaussianProductMeasure (ℤ ⊕ (ℕ × ℤ))).real {ω |
        gaussianDegreeIntervalZeroCount (s j+(h:ℤ)) a b (reindexCoefficients Sum.inl ω) ≠
          gaussianDegreeIntervalZeroCount (s j+(h:ℤ)) a b (gaussianDegreeBlockCoefficients s t j ω)} ≤
        C*(1+(b-a)^2)*Real.exp (-(h:ℝ)*Real.exp (-2*T)/3) := by
  obtain ⟨C,hC,herr⟩ := exists_gaussianDegreeRestart_count_exp_bound
  refine ⟨C,hC,?_⟩
  intro s t j h hj a b hab T hT
  let P := reindexCoefficients (blockRestartProjectionIndex (s j) j)
  let μ := gaussianProductMeasure (ℤ ⊕ (ℕ × ℤ))
  let ν := gaussianProductMeasure (ℤ ⊕ ℕ)
  let A := {ω | gaussianDegreeIntervalZeroCount (s j+(h:ℤ)) a b (reindexCoefficients Sum.inl ω) ≠
    gaussianIntervalZeroCount a b (reindexCoefficients (degreeRestartIndex (s j) h) ω)}
  have hP : MeasurePreserving P μ ν :=
    ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _
      (blockRestartProjectionIndex_injective (s j) j)⟩
  have hA : MeasurableSet A := (measurableSet_eq_fun
    ((measurable_gaussianDegreeIntervalZeroCount _ _ _).comp (measurable_reindexCoefficients _))
    ((measurable_gaussianIntervalZeroCount _ _).comp (measurable_reindexCoefficients _))).compl
  have he : {ω |
      gaussianDegreeIntervalZeroCount (s j+(h:ℤ)) a b (reindexCoefficients Sum.inl ω) ≠
      gaussianDegreeIntervalZeroCount (s j+(h:ℤ)) a b (gaussianDegreeBlockCoefficients s t j ω)} =
        P ⁻¹' A := by
    ext ω
    change (_ ≠ gaussianIntervalZeroCount a b (gaussianBackwardCoefficients _ _)) ↔
      (_ ≠ gaussianIntervalZeroCount a b
        (reindexCoefficients (degreeRestartIndex (s j) h) (P ω)))
    rw [gaussianBackwardCoefficients_block_eq_restart s t j h hj ω]
    rfl
  rw [he,hP.measureReal_preimage hA.nullMeasurableSet]
  exact herr (s j) h hab T hT

end KacLimitSet2611
