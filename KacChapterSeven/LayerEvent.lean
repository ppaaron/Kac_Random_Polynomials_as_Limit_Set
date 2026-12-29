import KacChapterSeven.PrefixProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def AfterStable (t : ℕ) (A : Set GapWorld) :=
  ∀ i : ℕ × ℕ, t ≤ i.1 → FreshStable i A

structure LayerEvent (μ : Measure GapWorld) (u v : ℕ) (E : Set GapWorld) (c : ℝ) : Prop where
  meas : MeasurableSet E
  nn : 0 ≤ c
  stable : AfterStable v E
  bound : ∀ A : Set GapWorld, MeasurableSet A → AfterStable u A → μ.real (A ∩ E) ≤ c*μ.real A

variable {μ : Measure GapWorld} {u v : ℕ}
  {c d : ℝ} {E F : Set GapWorld}

theorem AfterStable.inter (h : AfterStable u E) (g : AfterStable u F) :
    AfterStable u (E ∩ F) := fun i hi => (h i hi).inter (g i hi)

theorem AfterStable.mono (h : AfterStable u E) (huv : u ≤ v) :
    AfterStable v E := fun i hi => h i (huv.trans hi)

theorem AfterStable.biUnion {ι : Type} {S : Finset ι} {f : ι → Set GapWorld}
    (h : ∀ i ∈ S, AfterStable u (f i)) : AfterStable u (⋃ i ∈ S, f i) := by
  intro j hj z w
  simp only [mem_iUnion]
  exact exists_congr fun i => exists_congr fun hi => h i hi j hj z w

theorem LayerEvent.empty (μ : Measure GapWorld) (u v : ℕ) (hc : 0 ≤ c) :
    LayerEvent μ u v ∅ c :=
  ⟨MeasurableSet.empty,hc,fun _ _ _ _ => iff_of_false id id,fun A _ _ => by
    simpa using mul_nonneg hc (measureReal_nonneg (μ:=μ) (s:=A))⟩

theorem LayerEvent.mono (h : LayerEvent μ u v E c) (hc : c ≤ d) : LayerEvent μ u v E d :=
  ⟨h.meas,h.nn.trans hc,h.stable,fun A ha hf => (h.bound A ha hf).trans
    (mul_le_mul_of_nonneg_right hc measureReal_nonneg)⟩

theorem LayerEvent.biUnion {ι : Type} (S : Finset ι) (f : ι → Set GapWorld)
    (hc : 0 ≤ c) (h : ∀ i ∈ S, LayerEvent μ u v (f i) c) :
    LayerEvent μ u v (⋃ i ∈ S, f i) (S.card*c) := by
  refine ⟨MeasurableSet.biUnion S.countable_toSet (fun _ hi => (h _ hi).meas),
    by positivity,AfterStable.biUnion (fun _ hi => (h _ hi).stable),?_⟩
  intro A ha hf
  simp only [inter_iUnion]
  exact (measureReal_biUnion_finset_le S _).trans ((Finset.sum_le_sum
    (fun i hi => (h i hi).bound A ha hf)).trans_eq (by simp [mul_assoc]))

end KacChapterSeven
