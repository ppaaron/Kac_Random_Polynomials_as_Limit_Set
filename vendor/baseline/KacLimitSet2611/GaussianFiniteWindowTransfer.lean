import KacLimitSet2611.GaussianEndpointNegligible
import KacLimitSet2611.GaussianForwardCoordinates

/-! The edge count bounds the error in enlarging the finite core to
either open or closed unit interval. -/
open MeasureTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def finiteKacEvalRootCount (n : ℕ) (ξ : ℕ → ℝ) (S : Set ℝ) : ℕ :=
  {x | x∈S ∧ kacEval ξ n x=0}.ncard

theorem finiteKacEvalRootCount_eq_realRootCount {ξ : ℕ → ℝ} (hξ : ξ 0 ≠ 0) (n : ℕ) (S : Set ℝ) :
    finiteKacEvalRootCount n ξ S=realRootCount (kacPolynomial ξ n) S := by
  rw [realRootCount_eq_ncard_isRoot (kacPolynomial_ne_zero_of_constant hξ n)]
  unfold finiteKacEvalRootCount Polynomial.IsRoot
  simp only [kacPolynomial_eval]

private theorem finiteKacEvalRootSet_finite {ξ : ℕ → ℝ} (hξ : ξ 0 ≠ 0) (n : ℕ) (S : Set ℝ) :
    {x | x∈S ∧ kacEval ξ n x=0}.Finite :=
  (Polynomial.finite_setOf_isRoot (kacPolynomial_ne_zero_of_constant hξ n)).subset
    (fun x hx => by change (kacPolynomial ξ n).eval x=0; rw [kacPolynomial_eval]; exact hx.2)

theorem finiteKacEvalRootCount_mono {ξ : ℕ → ℝ} (hξ : ξ 0 ≠ 0) (n : ℕ) {A B : Set ℝ} (hAB : A ⊆ B) :
    finiteKacEvalRootCount n ξ A ≤ finiteKacEvalRootCount n ξ B := by
  rw [finiteKacEvalRootCount_eq_realRootCount hξ,finiteKacEvalRootCount_eq_realRootCount hξ]
  exact realRootCount_mono _ hAB

theorem finiteKacEvalRootCount_reflect (n : ℕ) (ξ : ℕ → ℝ) (r : ℝ) :
    finiteKacEvalRootCount n ξ (Icc (-1) (-r)) =
      finiteKacEvalRootCount n (alternatingKacCoefficients ξ) (Icc r 1) := by
  have h : (fun x : ℝ => -x) '' {x | x∈Icc r 1 ∧ kacEval (alternatingKacCoefficients ξ) n x=0} =
      {x | x∈Icc (-1) (-r) ∧ kacEval ξ n x=0} := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      exact ⟨⟨neg_le_neg hy.2,neg_le_neg hy.1⟩, (kacEval_alternating ξ n y).symm.trans hz⟩
    · rintro ⟨hx,hz⟩
      refine ⟨-x,⟨⟨?_,?_⟩,?_⟩,neg_neg _⟩
      · simpa only [neg_neg] using neg_le_neg hx.2
      · simpa only [neg_neg] using neg_le_neg hx.1
      · rw [kacEval_alternating,neg_neg,hz]
  unfold finiteKacEvalRootCount
  rw [←h,ncard_image_of_injective _ neg_injective]

private theorem finiteKacEvalRootCount_unit_le {ξ : ℕ → ℝ} (hξ : ξ 0 ≠ 0) (n : ℕ)
    {r : ℝ} {S : Set ℝ} (hS : S ⊆ Icc (-1) 1) :
    finiteKacEvalRootCount n ξ S ≤ finiteKacEvalRootCount n ξ (Icc (-r) r) +
      (finiteKacEvalRootCount n ξ (Icc r 1) +
        finiteKacEvalRootCount n (alternatingKacCoefficients ξ) (Icc r 1)) := by
  let A := {x | x∈Icc (-r) r ∧ kacEval ξ n x=0}
  let B := {x | x∈Icc r 1 ∧ kacEval ξ n x=0}
  let C := {x | x∈Icc (-1) (-r) ∧ kacEval ξ n x=0}
  have hsub : {x | x∈S ∧ kacEval ξ n x=0} ⊆ A ∪ (B ∪ C) := by
    rintro x ⟨hx,hz⟩
    have h := hS hx
    by_cases h₁ : x ≤ -r
    · exact Or.inr (Or.inr ⟨⟨h.1,h₁⟩,hz⟩)
    by_cases h₂ : r ≤ x
    · exact Or.inr (Or.inl ⟨⟨h₂,h.2⟩,hz⟩)
    exact Or.inl ⟨⟨(lt_of_not_ge h₁).le,(lt_of_not_ge h₂).le⟩,hz⟩
  have hfin : (A ∪ (B ∪ C)).Finite :=
    (finiteKacEvalRootSet_finite hξ n _).union
      ((finiteKacEvalRootSet_finite hξ n _).union (finiteKacEvalRootSet_finite hξ n _))
  have h := (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_union_le A (B ∪ C)).trans
    (Nat.add_le_add_left (Set.ncard_union_le B C) _))
  change finiteKacEvalRootCount n ξ S ≤ finiteKacEvalRootCount n ξ (Icc (-r) r)+
    (finiteKacEvalRootCount n ξ (Icc r 1)+finiteKacEvalRootCount n ξ (Icc (-1) (-r))) at h
  rwa [finiteKacEvalRootCount_reflect] at h

theorem ae_finiteKacEvalRootCount_unit_gap_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ξ : ℕ → Ω → ℕ → ℝ)
    (hξ : ∀ n, MeasurePreserving (ξ n) μ gaussianCoefficientMeasure)
    (S : Set ℝ) (hS : S ⊆ Icc (-1) 1)
    (hcore : ∀ n : ℕ, Icc (-Real.tanh (gaussianFiniteCoreEndpoint n))
      (Real.tanh (gaussianFiniteCoreEndpoint n)) ⊆ S) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (finiteKacEvalRootCount n (ξ n ω) S:ℝ)/Real.log (n:ℝ) -
      (finiteKacEvalRootCount n (ξ n ω) (Icc (-Real.tanh (gaussianFiniteCoreEndpoint n))
        (Real.tanh (gaussianFiniteCoreEndpoint n))):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have h₁ := ae_finiteKacPositiveEndpointCount_div_log_tendsto_zero ξ hξ
  have h₂ := ae_finiteKacPositiveEndpointCount_div_log_tendsto_zero
    (fun n => alternatingKacCoefficients ∘ ξ n)
    (fun n => alternatingKacCoefficients_preserving.comp (hξ n))
  have h₃ := ae_all_iff.mpr (fun n => (hξ n).quasiMeasurePreserving.ae gaussianCoefficient_constant_ne_zero_ae)
  filter_upwards [h₁,h₂,h₃] with ω hω₁ hω₂ hω₃
  have h := hω₁.add hω₂
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hmono := finiteKacEvalRootCount_mono (hω₃ n) n (hcore n)
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hmono)
      (Real.log_nonneg (by exact_mod_cast hn)))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let r := Real.tanh (gaussianFiniteCoreEndpoint n)
    have hlog := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
    have hle := finiteKacEvalRootCount_unit_le (hω₃ n) n (r := r) hS
    have hcast := div_le_div_of_nonneg_right (show
      (finiteKacEvalRootCount n (ξ n ω) S:ℝ)≤
        (finiteKacEvalRootCount n (ξ n ω) (Icc (-r) r):ℝ) +
          ((finiteKacPositiveEndpointCount n (ξ n ω):ℝ) +
          (finiteKacPositiveEndpointCount n (alternatingKacCoefficients (ξ n ω)):ℝ))
      by exact_mod_cast hle) hlog
    rw [add_div,add_div] at hcast
    exact (sub_le_iff_le_add'.mpr hcast)

end KacLimitSet2611
