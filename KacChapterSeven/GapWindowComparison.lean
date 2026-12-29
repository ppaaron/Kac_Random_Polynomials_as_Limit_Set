import KacChapterSeven.GapTrim

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

open scoped Classical in
def keptWindows (m b : Path) (L H : ℝ) (n : ℕ) (z : GapWorld) (i : GapLabels) :=
  ((Finset.range (gapCells L i.1)).filter fun j => InsideGap L H n i.1 j) \
    exceptionalWindows m b L H n z i

theorem gap_window_upper {m b : Path} {L H : ℝ} {n : ℕ} {z : GapWorld} (hz : gapChain L z) :
    (∑ i ∈ gapLabels L n, ∑ j ∈ keptWindows m b L H n z i,
      ((gapWindowRoots m b L n (gapSplice L H n z) i j).ncard:ℝ)) ≤ gapTotal L n (rotatedCount L) z := by
  classical
  have hJ : ∀ i ∈ gapLabels L n, keptWindows m b L H n z i ⊆ Finset.range (gapCells L i.1) :=
    fun _ _ => Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  refine le_trans ?_ (gap_cell_sum hz n _ hJ)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hj',hj''⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨hj₀,hi⟩ := Finset.mem_filter.mp hj'
  exact Nat.cast_le.mpr (le_of_not_gt (fun ht => hj'' (Finset.mem_filter.mpr ⟨hj₀,hi,ht⟩)))

def GoodWindows (m b : Path) (L η : ℝ) (n : ℕ) (z : GapWorld) :=
  windowMass m b L (gapTrim n) n z * Real.log (Real.log n) ≤ 2*η*Real.log n ∧
  (∑ i ∈ gapLabels L n, ∑ j ∈ keptWindows m b L (gapTrim n) n z i,
    ((gapWindowRoots m b L n (gapSplice L (gapTrim n) n z) i j).ncard:ℝ)) ≤ gapTotal L n (rotatedCount L) z

theorem gap_window_comparison {m b : Path} {L η : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hη : 0 < η) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {R : ℕ → Measure GapSample},
    GapEnvironment m b L P n R →
    (gapExperiment m R).real {z | ¬GoodWindows m b L η n z} ≤ (n:ℝ)^(-4:ℝ) := by
  obtain ⟨Q,_,hq⟩ := gap_approximation hp hL hη
  have hm := all_scales hp (by linarith)
  refine ⟨Q+1,?_⟩
  filter_upwards [hq,gap_trim_budget hp hL hη Q] with n hn ht R h
  letI := h.world hm
  apply le_trans _ (hn h _ ht.1 ht.2.1)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hv := ((byLayer_preserving hm).comp (h.splice hm (gapTrim n))).quasiMeasurePreserving.ae
    (validMarks_ae hm)
  filter_upwards [hv,h.chain hm hL] with z hz hc
  exact fun hf ha => hf ⟨ht.2.2 z ha hz,gap_window_upper hc⟩

end KacChapterSeven
