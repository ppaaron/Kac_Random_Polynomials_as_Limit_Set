import KacChapterSeven.GridWitness

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem RowGrid.subset {n C : ℕ} {y : ℝ} {S V : Finset RowIndex}
    (hg : RowGrid n C S y) (hv : V ⊆ S) : RowGrid n C V y :=
  ⟨hg.lo,hg.hi,fun s hs => hg.small s (hv hs),fun s hs => hg.scale s (hv hs),
    fun s hs => hg.room s (hv hs)⟩

theorem grid_joint {m b a c : Path} {L A B Λ κ y : ℝ} {n H C : ℕ}
    {S : Finset RowIndex} {σ : Bool → ℝ} (hσ : ∀ i, |σ i| = 1)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A)
    (h : LayerThreshold m b L A B Λ κ n H) (ho : RowOffsets m b a c B n)
    (hg : RowGrid n C S y) (v : S → Fin (C+1))
    (hv : ∀ s, v s = 0 ∨ H ≤ (v s).val) :
    (tableLaw m).real {w | w ∉ localFailure L A n m b ∧
      (∀ s : S, (v s).val ≤ gridRoots m b a σ n y s.val w / 2) ∧
      (∀ s : S, 0 < (v s).val → gridPass n c y s.val (v s).val)} ≤
      Real.exp (-(Λ*∑ s, ((v s).val:ℝ))) := by
  let F := activeThresholdRows S v
  let u := positiveThresholdHeight S v
  have hs : F ⊆ S := activeThresholdRows_subset _ _
  have hpos : ∀ s, 0 < u s := positiveThresholdHeight_positive _ _
  have he (s : RowIndex) (hs' : s ∈ F) :
      u s = (v ⟨s,hs hs'⟩).val :=
    (positiveThresholdHeight_on_active _ _ hs').trans (extendedThreshold_on_subtype S v ⟨s,hs hs'⟩)
  letI := table_probability (all_scales hp (by linarith))
  by_cases hpass : ∀ s ∈ F, gridPass n c y s (u s)
  · rw [←sum_positiveThresholdHeight_active S v]
    apply le_trans _ (grid_witness hσ hp hL hA h ho (hg.subset hs) u hpos
      (fun _ hx => positiveThresholdHeight_active_ge_baseline S v (fun _ => H) hv hx)
      (fun _ hx => positiveThresholdHeight_active_le_cap S v hx) hpass)
    refine measureReal_mono ?_
    rintro w ⟨hw,hr,_⟩
    exact ⟨hw,fun s h' => (he s h').trans_le (hr ⟨s,hs h'⟩)⟩
  · apply le_trans (b:=(tableLaw m).real ∅)
    · refine measureReal_mono ?_
      rintro w ⟨_,_,hg'⟩
      apply False.elim
      apply hpass
      intro s h'
      have he' := he s h'
      rw [he']
      exact hg' ⟨s,hs h'⟩ ((hpos s).trans_eq he')
    rw [measureReal_empty]
    positivity

end KacChapterSeven
