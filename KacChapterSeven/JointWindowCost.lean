import KacChapterSeven.JointExceptions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem BadWindow.joint {ι : Type} {I : Finset ι} {p : ι → ℝ} {u v : ι → ℕ}
    {m : Path} {R : Measure GapArray} [IsProbabilityMeasure R] {E : ι → Set GapWorld}
    (hm : ∀ i, 2 ≤ m i) (h : ∀ i ∈ I, BadWindow m R (u i) (v i) (E i) (p i))
    (hs : NoOverlap u v I) :
    (R.prod (tableLaw m)).real (eventIntersection E I) ≤ ∏ i ∈ I, (2*p i) := by
  classical
  letI := table_probability hm
  have hh (i) (hi : i ∈ I) := (h i hi).2
  choose! F G he hf hp hg using hh
  have he' : eventIntersection E I =
      eventIntersection (fun i => Prod.snd ⁻¹' F i ∪ G i) I := by
    apply iInter₂_congr
    exact he
  rw [he']
  apply union_joint (fun _ hi => (h _ hi).1)
  · intro J hj
    have hj' (j) (hu : j ∈ J) := hf _ (hj hu)
    have hs' : NoOverlap u v J := fun _ hu _ hv => hs _ (hj hu) _ (hj hv)
    have hme : MeasurableSet (eventIntersection F J) :=
      MeasurableSet.biInter J.countable_toSet (fun _ hu => (hj' _ hu).meas)
    have hjoint := FlagWindow.joint hm hj' hs'
    have ht : eventIntersection (fun i => (Prod.snd : GapWorld → MarkTable) ⁻¹' F i) J =
        Prod.snd ⁻¹' eventIntersection F J := by simp only [eventIntersection,preimage_iInter]
    rw [ht,measurePreserving_snd.measureReal_preimage hme.nullMeasurableSet,hjoint]
    exact Finset.prod_le_prod (fun _ _ => measureReal_nonneg) (fun _ hu => hp _ (hj hu))
  intro J hj
  exact LayerEvent.joint J u v G (fun i => p i ^ 2) (fun _ hu => hg _ (hj hu))
    (fun _ hu _ hv => hs _ (hj hu) _ (hj hv))

theorem joint_threshold_cost {m : Path} {R : Measure GapArray} [IsProbabilityMeasure R]
    (hm : ∀ i, 2 ≤ m i) {G K : Finset ℕ} {M : ℕ} {d : ℕ → ℕ} {p w : ℕ → ℝ}
    {E : ℕ × ℕ → Set GapWorld} {t : ℝ} (ht : 0 < t) (hM : 0 < M)
    (hs : SeparatedIndices G id M)
    (hp : ∀ i ∈ K, 0 ≤ p i) (hn : ∀ i ∈ K, 0 ≤ w i)
    (hd : ∀ i ∈ K, ∀ j ∈ K, w i ≤ w j → d i ≤ d j)
    (he : ∀ i ∈ G ×ˢ K, BadWindow m R (windowLeft Prod.fst (eventRadius d) i)
      (windowRight Prod.fst (eventRadius d) i) (E i) (p i.2)) :
    ∃ Y, ExponentialCost (R.prod (tableLaw m)) Y t
        (G.card * ∑ i ∈ K, 2*p i*Real.exp (t * windowPrice M d w i)) ∧
      ControlsThresholds G K w E Y := by
  letI := table_probability hm
  exact threshold_cost G K M d (fun i => 2*p i) w E ht hM hs
    (fun i hi => (he i hi).meas) (fun i hi => mul_nonneg (by norm_num) (hp i hi)) hn hd
    (fun _ hi hh => BadWindow.joint (p:=p ∘ Prod.snd) hm (fun _ hj => he _ (hi hj)) hh)

end KacChapterSeven
