import KacChapterSeven.WindowCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

abbrev MarkIndex := ℕ × ℕ

def flagBit (i : MarkIndex) (w : MarkTable) := decide (flagAt i w = 1)

def flagPattern (S : Finset MarkIndex) (w : MarkTable) : S → Bool :=
  fun i => flagBit i w

def UsesFlags (S : Finset MarkIndex) (E : Set MarkTable) :=
  ∀ x y, flagPattern S x = flagPattern S y → (x ∈ E ↔ y ∈ E)

theorem isActive_meas : Measurable (fun z : ℝ => decide (z = 1)) := by
  have he : (fun z : ℝ => decide (z = 1)) = fun z => if z = 1 then true else false := by
    ext z; by_cases h : z = 1 <;> simp [h]
  rw [he]
  exact Measurable.ite (measurableSet_singleton (1:ℝ)) measurable_const measurable_const

theorem flagBit_meas (i : MarkIndex) : Measurable (flagBit i) :=
  isActive_meas.comp (tableEntry_meas i).fst

theorem flagPattern_meas (S : Finset MarkIndex) : Measurable (flagPattern S) :=
  measurable_pi_lambda _ (fun i => flagBit_meas i)

theorem flagPattern_fresh (S : Finset MarkIndex) (i : MarkIndex) (z : GapWorld) (u : ℝ) :
    flagPattern S (freshPair i z u).2 = flagPattern S z.2 := by
  ext j
  simp only [flagPattern,flagBit,fresh_pair_flag]

variable {S T : Finset MarkIndex} {E F : Set MarkTable}

theorem flagPattern_mono (h : S ⊆ T) {x y : MarkTable}
    (he : flagPattern T x = flagPattern T y) : flagPattern S x = flagPattern S y := by
  ext i
  exact congrFun he ⟨i,h i.2⟩

theorem UsesFlags.mono (h : UsesFlags S E) (ht : S ⊆ T) : UsesFlags T E :=
  fun _ _ hh => h _ _ (flagPattern_mono ht hh)

theorem UsesFlags.eq (h : UsesFlags S E) : E = flagPattern S ⁻¹' (flagPattern S '' E) := by
  ext x
  exact ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨y,hy,he⟩; exact (h y x he).mp hy⟩

theorem UsesFlags.meas (h : UsesFlags S E) : MeasurableSet E := by
  rw [h.eq]
  exact ((Set.to_countable _).measurableSet).preimage (flagPattern_meas S)

theorem UsesFlags.independent {m : Path} (hm : ∀ i, 2 ≤ m i)
    (h : UsesFlags S E) (g : UsesFlags T F) (hd : Disjoint S T) :
    (tableLaw m).real (E ∩ F) = (tableLaw m).real E * (tableLaw m).real F := by
  have hi : iIndepFun flagBit (tableLaw m) := (flag_independent hm).comp
    (fun _ z => decide (z = 1)) (fun _ => isActive_meas)
  have hj : IndepFun (flagPattern S) (flagPattern T) (tableLaw m) :=
    hi.indepFun_finset S T hd flagBit_meas
  rw [h.eq,g.eq]
  simp only [measureReal_def,hj.measure_inter_preimage_eq_mul _ _
    ((Set.to_countable _).measurableSet) ((Set.to_countable _).measurableSet),ENNReal.toReal_mul]

end KacChapterSeven
