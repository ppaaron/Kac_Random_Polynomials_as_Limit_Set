import KacChapterSeven.UniformCentralForward

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

theorem uniform_central : UniformCentral := by
  intro V hv δ hd
  obtain ⟨u,p,hu,hp,hf⟩ := uniform_central_forward hv hd
  obtain ⟨v,q,hw,hq,hr⟩ := uniform_central_reverse hv hd
  refine ⟨min u v,min p q,lt_min hu hw,lt_min hp hq,?_⟩
  intro N η hη
  filter_upwards [hf N _ (half_pos hη),hr N _ (half_pos hη)] with m hforward hreverse
  intro h L hl s hs Q hc hb
  let ν := unitLaw h L s
  letI : IsProbabilityMeasure ν := unit_probability hl s
  letI := hc.1
  have hν : StageAtMost V ν := ⟨h,L,s,hl,hs,rfl⟩
  have hsub (a : ℝ) (ha : min u v ≤ a) (n : ℕ) (hn : N ≤ n) :
      Q.real (signedPrefixFailure rowSign a n) ≤ min p q := by
    apply le_trans _ (hb n hn)
    refine measureReal_mono ?_
    rintro z ⟨j,hj,σ,hz⟩
    exact ⟨j,hj,σ,(mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)).trans hz⟩
  specialize hforward ν hν Q hc fun n hn => (hsub _ (min_le_left _ _) n hn).trans (min_le_left _ _)
  specialize hreverse ν hν Q hc fun n hn => (hsub _ (min_le_right _ _) n hn).trans (min_le_right _ _)
  have hset : lateVisit (centralBad δ) m ⊆
      lateVisit (centralForward δ) m ∪ lateVisit (centralReverse δ) m := by
    rintro x ⟨b,hb,n,hn,hx|hx⟩
    · exact Or.inl ⟨b,hb,n,hn,hx⟩
    · exact Or.inr ⟨b,hb,n,hn,hx⟩
  exact (measureReal_mono hset).trans ((measureReal_union_le _ _).trans
    ((add_le_add hforward hreverse).trans_eq (add_halves _)))

/-- The stage-uniform next-layer estimate in the sparse construction of Appendix C.3. -/
theorem uniform_next_layer : UniformNextLayer :=
  next_layer_from_regions uniform_shallow uniform_central

/-- Theorem 1.4(iii). The distribution, all moment conditions and both root conclusions
are obtained without any extra assumptions. -/
theorem example_three_verified : ExampleThree :=
  example_three_of_C2 uniform_next_layer

end KacChapterSeven
