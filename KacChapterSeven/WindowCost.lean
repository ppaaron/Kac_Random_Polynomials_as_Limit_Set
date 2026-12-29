import KacChapterSeven.DisjointWindows

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem window_cost (J : Finset ι) (M : ℕ) (x d : ι → ℕ) (p w : ι → ℝ)
    (E : ι → Set Ω) {t : ℝ} (ht : 0 < t) (hm : 0 < M)
    (he : ∀ i ∈ J, MeasurableSet (E i)) (hp : ∀ i ∈ J, 0 ≤ p i)
    (hn : ∀ i ∈ J, 0 ≤ w i)
    (hd : ∀ i ∈ J, ∀ j ∈ J, w i ≤ w j → d i ≤ d j)
    (hb : ∀ I ⊆ J, NoOverlap (windowLeft x d) (windowRight x d) I →
      μ.real (eventIntersection E I) ≤ ∏ i ∈ I, p i) :
    ∃ Y, ExponentialCost μ Y t (∑ i ∈ J, p i*Real.exp (t * windowPrice M d w i)) ∧
      ∀ z, ∀ I ⊆ J, SeparatedIndices I x M → (∀ i ∈ I, z ∈ E i) →
        (∑ i ∈ I, w i) ≤ Y z := by
  obtain ⟨Y,hy,hu⟩ := selection_cost J _ p (windowPrice M d w) E ht
    (show NoOverlap (windowLeft x d) (windowRight x d) ∅ by simp [NoOverlap]) he hp hb
  refine ⟨Y,hy,?_⟩
  intro z I hi hs h
  obtain ⟨U,ht',hf,hw⟩ := select_windows hs hm d w (fun _ hj => hn _ (hi hj))
    (fun _ hj _ hk => hd _ (hi hj) _ (hi hk))
  exact hw.trans (hu z U (ht'.trans hi) hf (fun _ hj => h _ (ht' hj)))

def ControlsThresholds (G R : Finset ℕ) (w : ℕ → ℝ) (E : ℕ × ℕ → Set Ω) (Y : Ω → ℝ) :=
  ∀ z, ∀ I ⊆ G, ∀ r : ℕ → ℕ, (∀ i ∈ I, r i ∈ R ∧ z ∈ E (i,r i)) →
    (∑ i ∈ I, w (r i)) ≤ Y z

def eventRadius (d : ℕ → ℕ) (i : ℕ × ℕ) := d i.2

theorem threshold_cost (G R : Finset ℕ) (M : ℕ) (d : ℕ → ℕ) (p w : ℕ → ℝ)
    (E : ℕ × ℕ → Set Ω) {t : ℝ} (ht : 0 < t) (hm : 0 < M)
    (hs : SeparatedIndices G id M)
    (he : ∀ i ∈ G ×ˢ R, MeasurableSet (E i)) (hp : ∀ i ∈ R, 0 ≤ p i)
    (hn : ∀ i ∈ R, 0 ≤ w i) (hd : ∀ i ∈ R, ∀ j ∈ R, w i ≤ w j → d i ≤ d j)
    (hb : ∀ I ⊆ G ×ˢ R, NoOverlap (windowLeft Prod.fst (eventRadius d))
      (windowRight Prod.fst (eventRadius d)) I →
      μ.real (eventIntersection E I) ≤ ∏ i ∈ I, p i.2) :
    ∃ Y, ExponentialCost μ Y t (G.card * ∑ i ∈ R, p i*Real.exp (t * windowPrice M d w i)) ∧
      ControlsThresholds G R w E Y := by
  obtain ⟨Y,hy,hu⟩ := window_cost (μ:=μ) (G ×ˢ R) M Prod.fst (eventRadius d)
    (p ∘ Prod.snd) (w ∘ Prod.snd) E ht hm he
    (fun _ hi => hp _ (Finset.mem_product.mp hi).2)
    (fun _ hi => hn _ (Finset.mem_product.mp hi).2)
    (fun _ hi _ hj => hd _ (Finset.mem_product.mp hi).2 _ (Finset.mem_product.mp hj).2) hb
  refine ⟨Y,?_,?_⟩
  · simpa only [Finset.sum_product,Function.comp_apply,windowPrice,eventRadius,
      Finset.sum_const,nsmul_eq_mul] using hy
  intro z I hi r hr
  let f (i : ℕ) := (i,r i)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have h1 : I.image f ⊆ G ×ˢ R := by
    intro y hh
    obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hh
    exact Finset.mem_product.mpr ⟨hi hj,(hr i hj).1⟩
  have h2 : SeparatedIndices (I.image f) Prod.fst M := by
    intro x hx y hy h
    obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hk,rfl⟩ := Finset.mem_image.mp hy
    exact hs _ (hi hj) _ (hi hk) (fun e => h (congrArg f e))
  have h3 : ∀ y ∈ I.image f, z ∈ E y := by
    intro y hh
    obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hh
    exact (hr i hj).2
  have hh := hu z _ h1 h2 h3
  rw [Finset.sum_image hf.injOn] at hh
  exact hh

end KacChapterSeven
