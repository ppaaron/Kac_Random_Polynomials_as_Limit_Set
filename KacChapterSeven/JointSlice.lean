import KacChapterSeven.FreshSlice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem fresh_finite {m : Path} (hm : ∀ i, 2 ≤ m i)
    (P : Measure GapArray) [IsProbabilityMeasure P] {ι : Type} (V : Finset ι)
    (i : ι → ℕ × ℕ) (E : ι → Set GapWorld) {A : Set GapWorld} (ha : MeasurableSet A)
    (he : ∀ y ∈ V, MeasurableSet (E y)) (hf : ∀ y ∈ V, FreshStable (i y) A)
    (hs : ∀ y ∈ V, ∀ t ∈ V, y ≠ t → ∀ z ∈ A, ∀ u, freshPair (i y) z u ∈ E t ↔ z ∈ E t)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ y ∈ V, ∀ z ∈ A, ∀ u v, freshPair (i y) z u ∈ E y → freshPair (i y) z v ∈ E y →
      |u-v| ≤ d) :
    (P.prod (tableLaw m)).real (A ∩ ⋂ y ∈ V, E y) ≤
      (2*d)^V.card*(P.prod (tableLaw m)).real A := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert y V hy ih =>
    have hv : V ⊆ insert y V := Finset.subset_insert _ _
    have ht := Finset.mem_insert_self y V
    have hrec := ih (fun _ hh => he _ (hv hh)) (fun _ hh => hf _ (hv hh))
      (fun _ hh _ hh' => hs _ (hv hh) _ (hv hh')) (fun _ hh => h _ (hv hh))
    have han : MeasurableSet (A ∩ ⋂ t ∈ V, E t) := ha.inter
      (MeasurableSet.biInter V.countable_toSet (fun _ hh => he _ (hv hh)))
    have hfn : FreshStable (i y) (A ∩ ⋂ t ∈ V, E t) := by
      intro z u
      simp only [mem_inter_iff,mem_iInter,hf y ht z u]
      exact and_congr_right fun hz => forall_congr' fun t => forall_congr' fun ht' =>
        hs y ht t (hv ht') (by rintro rfl; contradiction) z hz u
    have hF := fresh_slice hm P han (he y ht) hfn hd (fun z hz => h y ht z hz.1)
    have hU : (A ∩ ⋂ t ∈ insert y V, E t) = (A ∩ ⋂ t ∈ V, E t) ∩ E y := by
      ext z
      simp [and_comm,and_left_comm]
    rw [hU,Finset.card_insert_of_notMem hy,pow_succ',mul_assoc]
    exact hF.trans (mul_le_mul_of_nonneg_left hrec (by positivity))

theorem thin_test_diameter {c η δ u v x y : ℝ} (hc : 0 < c)
    (hd : c * |u-v| ≤ |x-y|) (hx : |x| ≤ η) (hy : |y| ≤ η)
    (hh : η ≤ δ*c) : |u-v| ≤ 2*δ := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [hd,hx,hy,hh,abs_sub x y]

end KacChapterSeven
