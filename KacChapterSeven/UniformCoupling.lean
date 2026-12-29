import KacChapterSeven.StageComparison

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet
open KacFiniteMomentLimitSet (measureReal_preimage_le_of_preserving)

def CoupledToGaussian (μ : Measure ℝ) (Q : Measure (Path × Path)) :=
  IsProbabilityMeasure Q ∧ Q.map Prod.fst = iidCoefficientMeasure μ ∧ Q.map Prod.snd = gaussianCoefficientMeasure

theorem add_next_layer {h M : Path} (hp : SparseParameters h M) (s : ℕ)
    {Q : Measure (Path × Path)} (hQ : CoupledToGaussian (unitLaw h M s) Q)
    {β : Bool → ℝ} (hβ : ∀ σ, |β σ| = 1) {u q : ℝ}
    (hu : 0 < u) (hq : 0 < q) (hsmall : h s ≤ q*u^2/64) :
    ∃ Q', CoupledToGaussian (unitLaw h M (s+1)) Q' ∧
      ∀ n : ℕ, 0 < n → Q.real (signedPrefixFailure β (u/2) n) ≤ q/2 →
        Q'.real (signedPrefixFailure β u n) ≤ q := by
  letI := hQ.1
  letI := sample_probability hp
  have hpath := unit_preserving hp s
  obtain ⟨R,hR,hfst,hsnd,heq⟩ := exists_sample_with_statistic Q (sampleLaw h M)
    measurable_fst hpath.measurable (hQ.2.1.trans hpath.map_eq.symm)
  letI : IsProbabilityMeasure R := hR
  let F := fun z : (Path × Path) × ArraySpace => (unitPath h (s+1) z.2, z.1.2)
  have hf : Measurable F :=
    ((unit_preserving hp (s+1)).measurable.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have ha : MeasurePreserving Prod.fst R Q := ⟨measurable_fst,hfst⟩
  have hb : MeasurePreserving Prod.snd R (sampleLaw h M) := ⟨measurable_snd,hsnd⟩
  refine ⟨R.map F,⟨Measure.isProbabilityMeasure_map hf.aemeasurable,?_,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst hf]
    exact ((unit_preserving hp (s+1)).comp hb).map_eq
  · rw [Measure.map_map measurable_snd hf]
    exact ((show MeasurePreserving Prod.snd Q gaussianCoefficientMeasure from
      ⟨measurable_snd,hQ.2.2⟩).comp ha).map_eq
  · intro n hn hfq
    let E := pairStage h s ⁻¹' signedPrefixFailure β (u/2) n
    let B := signedPrefixFailure β (u/2) n
    have hsub : F ⁻¹' signedPrefixFailure β u n ≤ᵐ[R]
        ((Prod.snd ⁻¹' E ∪ Prod.fst ⁻¹' B) : Set ((Path × Path) × ArraySpace)) := by
      filter_upwards [heq] with z hz
      intro hw
      rcases signed_prefix_failure_triangle β u n (unitPath h (s+1) z.2)
        (unitPath h s z.2) z.1.2 hw with h|h
      · exact Or.inl h
      · rw [← hz] at h
        exact Or.inr h
    rw [map_measureReal_apply hf (measurableSet_signedPrefixFailure β u n)]
    apply (measureReal_mono_of_ae_subset hsub).trans
    apply (measureReal_union_le _ _).trans
    apply (add_le_add (measureReal_preimage_le_of_preserving hb E)
      (measureReal_preimage_le_of_preserving ha B)).trans
    exact (add_le_add (stage_failure_probability hp s hβ hu hq hsmall hn) hfq).trans_eq (by ring)

/-- Full uniform signed block coupling for the actual finite stages. The
degree threshold precedes the quantifier over amplitudes. The coupling
itself can depend on the amplitude and works at every larger length. -/
theorem uniform_stage_gaussian_coupling {h L : Path} (hp : SparseParameters h L) (s : ℕ)
    {β : Bool → ℝ} (hβ : ∀ σ, |β σ| = 1) {u q : ℝ}
    (hu : 0 < u) (hq : 0 < q) (hsmall : h s ≤ q*u^2/64) :
    ∃ N : ℕ, ∀ M, SparseParameters h M → (∀ i < s, M i = L i) →
      ∃ Q, CoupledToGaussian (unitLaw h M (s+1)) Q ∧
        ∀ n ≥ N, Q.real (signedPrefixFailure β u n) ≤ q := by
  letI := unit_probability hp s
  obtain ⟨h2,h0,h1⟩ := unit_standard hp s
  obtain ⟨Q,hQ,hX,hG,hgood⟩ := second_moment_qualitative_signed_path_coupling h2 h0 h1
    β hβ (half_pos hu) (half_pos hq)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℕ)).and hgood)
  refine ⟨N,fun M hm he => ?_⟩
  have hsame : unitLaw h M s = unitLaw h L s := by
    rw [unitLaw_map,unitLaw_map,stage_local hm hp he]
  have hc : CoupledToGaussian (unitLaw h M s) Q := by
    rw [hsame]; exact ⟨hQ,hX,hG⟩
  obtain ⟨Q',hc',hprob⟩ := add_next_layer hm s hc hβ hu hq hsmall
  exact ⟨Q',hc',fun n hn => hprob n (hN n hn).1 (hN n hn).2⟩

end KacChapterSeven
