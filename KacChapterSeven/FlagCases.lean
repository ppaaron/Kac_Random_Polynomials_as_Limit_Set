import KacChapterSeven.WideTest

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def flagClass (S : Finset MarkIndex) (a : S → Bool) :=
  {z : GapWorld | flagPattern S z.2 = a}

theorem flagClass_meas {S : Finset MarkIndex} (a : S → Bool) : MeasurableSet (flagClass S a) :=
  ((flagPattern_meas S).comp measurable_snd) (measurableSet_singleton a)

theorem flagClass_stable {S : Finset MarkIndex} (a : S → Bool) (t : ℕ) :
    AfterStable t (flagClass S a) := by
  intro i _ z u
  simp only [flagClass,mem_setOf_eq,flagPattern_fresh]

theorem flag_cases {μ : Measure GapWorld} [IsProbabilityMeasure μ] {u v : ℕ} {c : ℝ}
    (S : Finset MarkIndex) (P Q : GapWorld → Prop) (hc : 0 ≤ c)
    (h : ∀ z, P z → ∀ E : Set GapWorld, MeasurableSet E → AfterStable u E →
      (∀ y ∈ E, flagPattern S y.2 = flagPattern S z.2) →
      ∃ W, LayerEvent (μ.restrict E) u v W c ∧ ∀ y ∈ E, P y → y ∉ W → Q y) :
    ∃ W, LayerEvent μ u v W c ∧ ∀ y, P y → y ∉ W → Q y := by
  classical
  have hh (a : S → Bool) : ∃ W, LayerEvent (μ.restrict (flagClass S a)) u v W c ∧
      ∀ y ∈ flagClass S a, P y → y ∉ W → Q y := by
    by_cases he : ∃ z ∈ flagClass S a, P z
    · obtain ⟨z,hz,hp⟩ := he
      exact h z hp _ (flagClass_meas _) (flagClass_stable _ _)
        (fun y hy => Eq.trans hy (Eq.symm hz))
    exact ⟨∅,LayerEvent.empty _ _ _ hc,fun y hy hp => (he ⟨y,hy,hp⟩).elim⟩
  choose W hW hw using hh
  have hd : (↑(Finset.univ : Finset (S → Bool)) : Set (S → Bool)).PairwiseDisjoint
      (flagClass S) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun _ ha hb => hab (Eq.trans (Eq.symm ha) hb))
  refine ⟨_,LayerEvent.partition _ (flagClass S) W hc hd (fun a _ => flagClass_meas a)
    (fun a _ => flagClass_stable a v) (fun a _ => hW a),?_⟩
  intro y hy h'
  let a := flagPattern S y.2
  exact hw a y rfl hy (fun he => h' (mem_iUnion₂.mpr ⟨a,Finset.mem_univ _,rfl,he⟩))

theorem earlyPairs_eq {m : Path} {M N n i : ℕ} {y z : MarkTable}
    (h : flagPattern (markRectangle N n) y = flagPattern (markRectangle N n) z) :
    earlyPairs m M N n i y = earlyPairs m M N n i z := by
  classical
  apply Finset.filter_congr
  intro p hp
  have he : decide (flagAt p y = 1) = decide (flagAt p z = 1) := congrFun h ⟨p,hp⟩
  exact and_congr_right (fun _ => by simpa using he)

end KacChapterSeven
