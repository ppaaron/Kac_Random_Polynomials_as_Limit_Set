import KacLimitSet2611.GaussianOrderedSignRecurrence
import KacLimitSet2611.OrderedPfaffian

/-! The Pfaffian formula for sign moments of the stationary real Gaussian power
series, at an arbitrary number of strictly increasing times. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def gaussianListSignMoment (s : List ℝ) : ℝ :=
  ∫ ω, (s.map fun t => Real.sign (gaussianRegularProcess t ω)).prod ∂gaussianCoefficientMeasure

private theorem list_prod_eq_fin_prod {α M : Type*} [CommMonoid M]
    (s : List α) (f : α → M) : (s.map f).prod = ∏ i : Fin s.length, f (s.get i) := by
  rw [← List.prod_ofFn]
  congr 1
  calc
    s.map f = (List.ofFn s.get).map f := congrArg (List.map f) (List.ofFn_get s).symm
    _ = List.ofFn (fun i => f (s.get i)) := List.map_ofFn

private theorem list_prod_eraseIdx_eq_prod_subtype {α M : Type*} [DecidableEq α]
    [CommMonoid M] (s : List α) (hs : s.Nodup) (i : Fin s.length) (f : α → M) :
    ((s.eraseIdx i.val).map f).prod = ∏ j : {j : Fin s.length // j ≠ i}, f (s.get j.val) := by
  classical
  have hinj : Function.Injective s.get := fun _ _ h => (List.nodup_iff_injective_get.mp hs) h
  have he : (s.erase (s.get i)).toFinset =
      (Finset.univ.filter (fun j : Fin s.length => j ≠ i)).image s.get := by
    ext x
    simp only [List.mem_toFinset, hs.mem_erase_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxi, hx⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨j, fun h => hxi (congrArg s.get h), rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨fun h => hji (hinj h), List.get_mem _ _⟩
  rw [← hs.erase_get i, ← List.prod_toFinset _ (hs.erase _), he, Finset.prod_image hinj.injOn]
  exact Finset.prod_subtype _ (by simp) _

private theorem gaussianListSignMoment_eraseIdx {s : List ℝ} (hs : s.Nodup)
    (i : Fin s.length) :
    gaussianListSignMoment (s.eraseIdx i.val) =
      shiftedGaussianSignMoment (fun j : {j : Fin s.length // j ≠ i} => s.get j.val) 0 := by
  unfold gaussianListSignMoment shiftedGaussianSignMoment shiftedGaussianSignProduct
  simp only [Pi.zero_apply, add_zero, list_prod_eraseIdx_eq_prod_subtype s hs i]

theorem gaussianListSignMoment_eq_orderedPfaffian :
    ∀ (s : List ℝ), s.Pairwise (· < ·) →
      gaussianListSignMoment s = orderedPfaffian gaussianOrderedSignKernel s
  | [], _ => by simp [gaussianListSignMoment, orderedPfaffian_nil]
  | x :: t, hs => by
      obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
      have hmono : StrictMono t.get := fun _ _ hij => List.pairwise_iff_get.mp ht _ _ hij
      have hfirst : ∀ i : Fin t.length, x < t.get i := fun i => hx _ (List.get_mem _ _)
      have hnodup : t.Nodup := ht.imp (fun h => LT.lt.ne h)
      calc
        gaussianListSignMoment (x :: t) = gaussianSignMomentWithLead x t.get := by
          simp only [gaussianListSignMoment, List.map_cons, List.prod_cons, list_prod_eq_fin_prod,
            gaussianSignMomentWithLead]
        _ = orderedPfaffian gaussianOrderedSignKernel (x :: t) := by
          rw [gaussianSignMomentWithLead_eq_ordered_sum t.get hmono x hfirst, orderedPfaffian_cons]
          apply Finset.sum_congr rfl
          intro i _
          rw [← gaussianListSignMoment_eraseIdx hnodup i,
            gaussianListSignMoment_eq_orderedPfaffian _ (ht.sublist (List.eraseIdx_sublist _ _))]
termination_by s _ => s.length
decreasing_by exact Nat.lt_succ_of_le (List.eraseIdx_sublist t i.val).length_le

end KacLimitSet2611
