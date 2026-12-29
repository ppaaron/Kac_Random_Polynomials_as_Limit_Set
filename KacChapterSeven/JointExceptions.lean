import KacChapterSeven.FlagWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem union_joint {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Finset ι} {p : ι → ℝ} {E F : ι → Set Ω}
    (hp : ∀ i ∈ I, 0 ≤ p i)
    (he : ∀ J ⊆ I, μ.real (eventIntersection E J) ≤ ∏ i ∈ J, (p i)^2)
    (hf : ∀ J ⊆ I, μ.real (eventIntersection F J) ≤ ∏ i ∈ J, (p i)^2) :
    μ.real (eventIntersection (fun i => E i ∪ F i) I) ≤ ∏ i ∈ I, (2*p i) := by
  classical
  let Z (J : Finset ι) := eventIntersection E J ∩ eventIntersection F (I \ J)
  have h : eventIntersection (fun i => E i ∪ F i) I ⊆ ⋃ J ∈ I.powerset, Z J := by
    intro z hz
    let J := I.filter fun i => z ∈ E i
    refine mem_iUnion₂.mpr ⟨J,Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      mem_iInter₂.mpr (fun _ hj => (Finset.mem_filter.mp hj).2),mem_iInter₂.mpr ?_⟩
    intro i hi
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hi
    exact (mem_iInter₂.mp hz i hu).resolve_left (fun he' => hv (Finset.mem_filter.mpr ⟨hu,he'⟩))
  have hy (J : Finset ι) (hj : J ∈ I.powerset) : μ.real (Z J) ≤ ∏ i ∈ I, p i := by
    have hj' := Finset.mem_powerset.mp hj
    have he' := (measureReal_mono (μ:=μ) (show Z J ⊆ eventIntersection E J from
      inter_subset_left)).trans (he J hj')
    have hf' := (measureReal_mono (μ:=μ) (show Z J ⊆ eventIntersection F (I \ J)
      from inter_subset_right)).trans (hf _ Finset.sdiff_subset)
    have h2 := mul_le_mul hf' he' measureReal_nonneg
      (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
    rw [Finset.prod_sdiff hj',Finset.prod_pow] at h2
    nlinarith only [h2,Finset.prod_nonneg hp]
  refine ((measureReal_mono h (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le I.powerset Z)).trans
    ((Finset.sum_le_sum hy).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,
    Nat.cast_ofNat,Finset.prod_mul_distrib,Finset.prod_const]

def BadWindow (m : Path) (R : Measure GapArray) (u v : ℕ) (E : Set GapWorld) (p : ℝ) :=
  0 ≤ p ∧ ∃ F G, E = (Prod.snd ⁻¹' F) ∪ G ∧ FlagWindow u v F ∧
    (tableLaw m).real F ≤ p^2 ∧ LayerEvent (R.prod (tableLaw m)) u v G (p^2)

theorem BadWindow.meas {m : Path} {R : Measure GapArray} {u v : ℕ} {E : Set GapWorld}
    {p : ℝ} (h : BadWindow m R u v E p) : MeasurableSet E := by
  obtain ⟨_,F,G,rfl,hF,_,hG⟩ := h
  exact (hF.meas.preimage measurable_snd).union hG.meas

end KacChapterSeven
