import Mathlib

/-! Finite cardinality and uniformly separated tuples. Empty tuples and singleton
tuples are included; cardinal comparisons explicitly require a finite set. -/

open Set TopologicalSpace

namespace KacLimitSet2611

theorem le_finite_ncard_iff_injective_tuple {T : Type*} (s : Set T) (hs : s.Finite) (n : ℕ) :
    n ≤ s.ncard ↔ ∃ x : Fin n → T, Function.Injective x ∧ ∀ i, x i ∈ s := by
  classical
  letI := hs.fintype
  constructor
  · intro h
    have hc : Fintype.card (Fin n) ≤ Fintype.card s := by
      simpa only [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        Nat.card_fin] using h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩
  · rintro ⟨x,hx,hmem⟩
    have hg : Function.Injective (fun i : Fin n => (⟨x i,hmem i⟩ : s)) := by
      intro i j h
      exact hx (congrArg Subtype.val h)
    have h := Fintype.card_le_of_injective _ hg
    simpa only [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_fin] using h

theorem injective_tuple_has_separation {T : Type*} [MetricSpace T]
    {n : ℕ} (x : Fin n → T) (hx : Function.Injective x) :
    ∃ m : ℕ, ∀ i j, i ≠ j → 1 / ((m : ℝ)+1) ≤ dist (x i) (x j) := by
  let I := {p : Fin n × Fin n // p.1 ≠ p.2}
  have hc : Continuous (fun p : I => dist (x p.val.1) (x p.val.2)) :=
    continuous_of_discreteTopology
  obtain ⟨ε,hε,he⟩ := (isCompact_univ : IsCompact (univ : Set I)).exists_forall_le'
    hc.continuousOn (a := (0 : ℝ)) (fun p _ => dist_pos.mpr (fun h => p.property (hx h)))
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  exact ⟨m,fun i j hij => hm.le.trans (he ⟨(i,j),hij⟩ (mem_univ _))⟩

def separatedTupleSet (T : Type*) [MetricSpace T] (n : ℕ) (ε : ℝ) : Set (Fin n → T) :=
  {x | ∀ i j, i ≠ j → ε ≤ dist (x i) (x j)}

theorem isClosed_separatedTupleSet (T : Type*) [MetricSpace T] (n : ℕ) (ε : ℝ) :
    IsClosed (separatedTupleSet T n ε) := by
  simp only [separatedTupleSet, setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))

theorem isCompact_separatedTupleSet (T : Type*) [MetricSpace T] [CompactSpace T]
    (n : ℕ) (ε : ℝ) : IsCompact (separatedTupleSet T n ε) :=
  (isClosed_separatedTupleSet T n ε).isCompact

theorem separatedTuple_injective {T : Type*} [MetricSpace T] {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (x : separatedTupleSet T n ε) : Function.Injective x.val := by
  intro i j h
  by_contra hij
  have hd := x.property i j hij
  rw [h,dist_self] at hd
  exact (not_le_of_gt hε) hd

end KacLimitSet2611
