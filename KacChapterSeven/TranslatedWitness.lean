import KacChapterSeven.TranslatedRolle

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def translationPhase (t σ : ℝ) (i : ℕ) := Real.exp (t*i)*σ^i

theorem translated_normalize {m b a : Path} {σ t : ℝ} {w : MarkTable} {n h : ℕ}
    {E : Finset ℕ} (hm : ∀ i, 2 ≤ m i)
    (hu : ∀ j : Fin ⌊jetFraction*h⌋₊,
      |(∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight E (jetSupport t h) t (jetOrder h j) i *
        translateRow t (rowTerm m b σ w) i) +
      (∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight E (jetSupport t h) t (jetOrder h j) i *
        (σ^i*translateRow t a i))| ≤ Real.exp (-(h:ℝ)/256)*scaleSD m b t⁻¹) :
    w ∈ layerJetEvent m b (translationPhase t σ) jetFraction (1/256) t h E
      (Finset.range (n+1)) (offsetJet m b (translateRow t a) σ t n h E) := by
  have hs := scaleSD_pos hm b t⁻¹
  rw [layerJet_linear]
  intro j
  have he : linearCoefficientJet (layerJetWeight m b (translationPhase t σ) jetFraction t h E)
      (Finset.range (n+1)) (fun i => localVariable m b i w) j =
      (∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight E (jetSupport t h) t (jetOrder h j) i *
        translateRow t (rowTerm m b σ w) i)/scaleSD m b t⁻¹ := by
    rw [linearCoefficientJet,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold layerJetWeight filteredNormalizedDerivativeWeight translateRow translationPhase rowTerm jetSupport jetOrder
    ring
  rw [he,offsetJet,neg_div,sub_neg_eq_add,←add_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,
    show -(1/256:ℝ)*h = -(h:ℝ)/256 by ring]
  exact hu j


theorem LayerRow.translated_witness {m b a c : Path} {L A B σ t : ℝ}
    {w : MarkTable} {n h : ℕ} (hr : LayerRow m b L A σ w n h)
    (he : EndpointParameters L A B t n h) (ho : RowOffsets m b a c B n)
    (hz : 2*h ≤ shallowLogRootCount (translateRow t (restoredRow m b σ w a)) n t) :
    w ∈ layerJetEvent m b (translationPhase t σ) jetFraction (1/256) t h (endpointFilter n c h)
      (Finset.range (n+1)) (offsetJet m b (translateRow t a) σ t n h (endpointFilter n c h)) := by
  have hz' : rowRoots (translateRow t (restoredRow m b σ w a)) n h t :=
    exists_ordered_log_root_witness_of_count _ _ _ _ (by
      have : 0 < h := Nat.cast_pos.mp (by linarith [hr.size] : (0:ℝ) < h)
      omega) hz
  apply translated_normalize (all_scales hr.params (by linarith [hr.large]))
  intro j
  have hu := hr.translated_rolle he ho (jet_kernel he.pos he.small he.floor (he.afford ho) j) hz'
  apply le_trans _ hu
  rw [←Finset.sum_add_distrib]
  exact le_of_eq (congrArg abs (Finset.sum_congr rfl (fun i _ => by
    unfold translateRow restoredRow
    ring)))

end KacChapterSeven
