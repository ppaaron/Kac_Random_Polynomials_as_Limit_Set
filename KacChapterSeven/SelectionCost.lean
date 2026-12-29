import KacChapterSeven.PackingCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem selection_cost (J : Finset ι) (Free : Finset ι → Prop) (p c : ι → ℝ)
    (E : ι → Set Ω) {t : ℝ} (ht : 0 < t) (h0 : Free ∅)
    (he : ∀ i ∈ J, MeasurableSet (E i)) (hp : ∀ i ∈ J, 0 ≤ p i)
    (hb : ∀ I ⊆ J, Free I → μ.real (eventIntersection E I) ≤ ∏ i ∈ I, p i) :
    ∃ Y, ExponentialCost μ Y t (∑ i ∈ J, p i*Real.exp (t*c i)) ∧
      ∀ z, ∀ I ⊆ J, Free I → (∀ i ∈ I, z ∈ E i) → (∑ i ∈ I, c i) ≤ Y z := by
  classical
  let G := J.powerset.filter Free
  have hg : G ⊆ J.powerset := Finset.filter_subset _ _
  let F (z) := ∑ I ∈ G, eventPrice t c E I z
  have hm (I) (hi : I ∈ G) : MeasurableSet (eventIntersection E I) :=
    MeasurableSet.biInter I.countable_toSet (fun _ hh => he _ (Finset.mem_powerset.mp (hg hi) hh))
  have h (z) (I) (hi : I ⊆ J) (hf : Free I) (hz : ∀ i ∈ I, z ∈ E i) :
      Real.exp (t*(∑ i ∈ I, c i)) ≤ F z := by
    have hh : I ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi,hf⟩
    have hs := Finset.single_le_sum (f:=fun I => eventPrice t c E I z)
      (fun I _ => eventPrice_nn _ _ _ _ _) hh
    dsimp only [eventPrice] at hs
    rw [indicator_of_mem (show z ∈ eventIntersection E I from mem_iInter₂.mpr hz)] at hs
    exact hs
  have hn (z) : 1 ≤ F z := by simpa using h z ∅ (Finset.empty_subset _) h0 (by simp)
  have hj : Measurable F := Finset.measurable_sum _ (fun I hi =>
    measurable_const.indicator (hm I hi))
  have ha : Integrable F μ := integrable_finset_sum _ (fun I hi =>
    (integrable_const _).indicator (hm I hi))
  have hh := eventPrice_sum (c:=c) t hg he hp (fun I hi =>
    hb I (Finset.mem_powerset.mp (hg hi)) (Finset.mem_filter.mp hi).2)
  refine ⟨_,cost_of_sum μ ht hj hn ha hh,?_⟩
  intro z I hi hf hz
  rw [le_div_iff₀ ht,mul_comm]
  exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le (hn z))).mpr (h z I hi hf hz)

def NoOverlap (u v : ι → ℕ) (I : Finset ι) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → u i ≤ u j → v i ≤ u j

theorem stable_selection_cost {ν : Measure GapWorld} [IsProbabilityMeasure ν]
    (J : Finset ι) (u v : ι → ℕ) (p c : ι → ℝ)
    (E : ι → Set GapWorld) {t : ℝ} (ht : 0 < t)
    (he : ∀ i ∈ J, LayerEvent ν (u i) (v i) (E i) (p i)) :
    ∃ Y, ExponentialCost ν Y t (∑ i ∈ J, p i*Real.exp (t*c i)) ∧
      ∀ z, ∀ I ⊆ J, NoOverlap u v I → (∀ i ∈ I, z ∈ E i) → (∑ i ∈ I, c i) ≤ Y z :=
  selection_cost J (NoOverlap u v) p c E ht (by simp [NoOverlap])
    (fun _ hi => (he _ hi).meas) (fun _ hi => (he _ hi).nn)
    (fun I hi hh => LayerEvent.joint I u v E p (fun _ hz => he _ (hi hz)) hh)

end KacChapterSeven
