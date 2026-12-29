import KacChapterSeven.SparseTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {w X δ : ℝ} {I : Finset ℕ} {r u v : ℕ}

theorem sparse_flag (h : I ⊆ Finset.Ico u v) :
    FlagWindow u v (sparseFailure w X δ I r) := by
  let B (J : Finset ℕ) := I ×ˢ meshWindow w δ J
  refine ⟨(sparseSets X δ I.card).biUnion B,?_,?_⟩
  · intro x y he
    have hf (J) (hj : J ∈ sparseSets X δ I.card) : occupied (B J) x = occupied (B J) y :=
      occupied_eq (flagPattern_mono (Finset.subset_biUnion_of_mem B hj) he)
    simp only [sparseFailure,mem_iUnion,mem_setOf_eq]
    exact ⟨fun ⟨J,hj,hh⟩ => ⟨J,hj,by rwa [←show occupied (I ×ˢ meshWindow w δ J) x =
      occupied _ y from hf J hj]⟩,fun ⟨J,hj,hh⟩ => ⟨J,hj,by rwa [show occupied
        (I ×ˢ meshWindow w δ J) x = occupied _ y from hf J hj]⟩⟩
  intro p hp
  obtain ⟨J,_,hj⟩ := Finset.mem_biUnion.mp hp
  exact h (Finset.mem_product.mp hj).1

theorem sparse_of_good {z : MarkTable} {U : Finset ℝ} {l : ℝ → ℝ}
    (hw : 0 < w) (hx : 0 ≤ X) (hd : 0 < δ)
    (h : z ∉ sparseFailure w X δ I r)
    (hu : U ⊆ (occupied (siteBox w X I) z).image (sitePosition w))
    (hl : (U.image l).card ≤ I.card) : BandSparse U l δ r := by
  intro V hv he
  have ha (x) (hx' : x ∈ V) : x ∈ Icc 0 X := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hu (hv hx'))
    exact ⟨div_nonneg (Nat.cast_nonneg _) hw.le,
      ((siteBox_mem hw hx).mp (Finset.mem_filter.mp hp).1).2⟩
  obtain ⟨J,hj,hc,hk⟩ := mesh_cover hd ha he
  have hb : V ⊆ (occupied (I ×ˢ meshWindow w δ J) z).image (sitePosition w) := by
    intro x hx'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hu (hv hx'))
    obtain ⟨k,hk,hx'⟩ := hk _ hx'
    have ht : 0 ≤ sparseRight δ k := by unfold sparseRight; positivity
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,Finset.mem_biUnion.mpr
        ⟨k,hk,(degreeWindow_mem hw ht).mpr hx'⟩⟩,(Finset.mem_filter.mp hp).2⟩,rfl⟩
  have hm : J ∈ sparseSets X δ I.card := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hj,hc.trans ((Finset.card_le_card (Finset.image_mono l hv)).trans hl)⟩
  by_contra! hh
  apply h
  refine mem_iUnion₂.mpr ⟨J,hm,?_⟩
  change (r:ℝ)/4 ≤ _
  have ha' := (Finset.card_le_card hb).trans Finset.card_image_le
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  exact_mod_cast (by omega : r ≤ (occupied (I ×ˢ meshWindow w δ J) z).card*4)

end KacChapterSeven
