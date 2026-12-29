import KacChapterSeven.PairGuard

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def selectedDegree (q c ε : ℝ) (K n : ℕ) (g : BiPath) :=
  K ≤ n ∧ n < 2*K ∧ bothGuard ε n g ∧
  (1/π-ε)*shortLength q K ≤ gaussianCenteredZeroCount (shortLength q K)
    (gaussianForwardCoefficients g) ∧
  (c-ε)*shortLength q K ≤ gaussianDegreeCenteredZeroCount n (shortLength q K) g

def forwardMiss (q ε : ℝ) (K : ℕ) := {g : BiPath |
  gaussianCenteredZeroCount (shortLength q K) (gaussianForwardCoefficients g) <
    (1/π-ε)*shortLength q K}

theorem forward_miss_tends {q ε : ℝ} (hq : 0 < q) (he : 0 < ε) :
    Tendsto (fun K => gaussianBilateralMeasure.real (forwardMiss q ε K)) atTop (𝓝 0) := by
  apply measureReal_tendsto_zero_of_ae_eventually_notMem (fun _ => measurableSet_lt
    ((measurable_gaussianCenteredZeroCount _).comp gaussianForwardCoefficients_preserving.measurable)
    measurable_const)
  filter_upwards [gaussianForwardCoefficients_preserving.quasiMeasurePreserving.ae
    ae_gaussianCenteredZeroCount_strong_law] with g hg
  have h := shortLength_growth hq
  filter_upwards [(hg.comp h).eventually (le_mem_nhds (sub_lt_self (1/π) he)),
    h.eventually (eventually_gt_atTop 0)] with K hk hp
  exact ((le_div_iff₀ hp).mp hk).not_gt

theorem selected_degree_exists {q c ε δ : ℝ} (hc : d < c) (hr : fraction*kacRate c < 1)
    (hq : 1/2 ≤ q) (hq' : q < fraction) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∃ F : Set BiPath, MeasurableSet F ∧ gaussianBilateralMeasure.real F ≤ δ ∧
      ∀ g ∉ F, ∃ n, selectedDegree q c ε K n g := by
  have hd' : 0 < δ/3 := by positivity
  filter_upwards [(both_typical he).tail hd',
    (forward_miss_tends (show 0 < q by linarith) he).eventually (ge_mem_nhds hd'),
    (supercritical_gaussian_miss hc hr hq hq' (sub_lt_self c he)).eventually
      (ge_mem_nhds hd')] with K ht hf hb
  obtain ⟨F,hm,hF,hg⟩ := ht
  refine ⟨F ∪ forwardMiss q ε K ∪ trialBelow K (powerCount q K) (c-ε),
    (hm.union (measurableSet_lt
      ((measurable_gaussianCenteredZeroCount _).comp gaussianForwardCoefficients_preserving.measurable)
      measurable_const)).union (trialBelow_meas _ _ _),?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    apply (add_le_add ((measureReal_union_le _ _).trans (add_le_add hF hf)) hb).trans
    linarith only
  · intro g h
    have hn : g ∉ trialBelow K (powerCount q K) (c-ε) := fun hh => h (Or.inr hh)
    simp only [trialBelow, mem_setOf_eq] at hn
    push Not at hn
    obtain ⟨n,h₁,h₂,h₃⟩ := hn
    exact ⟨n,h₁,h₂,hg g (fun hh => h (Or.inl (Or.inl hh))) n h₁,
      le_of_not_gt (fun hh => h (Or.inl (Or.inr hh))),h₃⟩

end KacChapterSeven
