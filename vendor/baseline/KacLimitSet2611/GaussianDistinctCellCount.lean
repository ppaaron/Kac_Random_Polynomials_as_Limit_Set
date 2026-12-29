import KacLimitSet2611.FiniteCellTuples
import KacLimitSet2611.GaussianCountMomentBounds
import KacLimitSet2611.GaussianHalfOpenGrid

/-! Counting ordered zero tuples through distinct cells, with eventual exactness. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace KacLimitSet2611

noncomputable def gaussianDistinctCellCount (L : ℝ) (k m : ℕ) (ω : ℕ → ℝ) : ℕ :=
  ∑ j : Fin k ↪ Fin (m+1), ∏ i : Fin k, gaussianIntervalZeroCount
    (gaussianGridPoint 0 L m (j i).val) (gaussianGridPoint 0 L m ((j i).val+1)) ω

theorem measurable_gaussianDistinctCellCount (L : ℝ) (k m : ℕ) :
    Measurable (gaussianDistinctCellCount L k m) := by
  unfold gaussianDistinctCellCount
  exact Finset.measurable_sum _ (fun j _ => Finset.measurable_prod _ (fun _ _ =>
    measurable_gaussianIntervalZeroCount _ _))

theorem gaussianDistinctCellCount_le_and_eventually_eq_ae {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      (∀ m, gaussianDistinctCellCount L k m ω ≤ (gaussianIntervalZeroCount 0 L ω).descFactorial k) ∧
      ∀ᶠ m in atTop, gaussianDistinctCellCount L k m ω = (gaussianIntervalZeroCount 0 L ω).descFactorial k := by
  classical
  filter_upwards [gaussianGrid_no_endpoint_zero_ae 0 L] with ω hω
  let S := {x | x ∈ Ico 0 L ∧ gaussianRegularProcess x ω = 0}
  letI : Fintype S := (gaussianHalfOpenZeroSet_finite 0 L ω).fintype
  let v (x : S) : Ico (0 : ℝ) L := ⟨x.val, x.property.1⟩
  let s (m : ℕ) : S → Fin (m+1) := gaussianGridCellIndex m ∘ v
  have hv : Function.Injective v := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Ico (0 : ℝ) L => (x : ℝ)) he)
  have hLω : gaussianRegularProcess L ω ≠ 0 := by
    simpa only [gaussianGridPoint_last] using hω 0 (0+1)
  have hcardS : Fintype.card S = gaussianIntervalZeroCount 0 L ω := by
    rw [gaussianIntervalZeroCount_eq_halfOpen_of_ne_zero hLω, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  have hcard (m : ℕ) (j : Fin (m+1)) : Fintype.card {x : S // s m x = j} =
      gaussianIntervalZeroCount (gaussianGridPoint 0 L m j.val)
        (gaussianGridPoint 0 L m (j.val+1)) ω := by
    let T := {x | x ∈ gaussianGridCell 0 L m j ∧ gaussianRegularProcess x ω = 0}
    letI : Fintype T := (gaussianHalfOpenZeroSet_finite (gaussianGridPoint 0 L m j.val)
      (gaussianGridPoint 0 L m (j.val+1)) ω).fintype
    have e : {x : S // s m x = j} ≃ T := by
      refine ⟨fun x => ⟨x.val.val, ?_, x.val.property.2⟩, fun x => ?_, ?_, ?_⟩
      · have hx := mem_gaussianGridCell_index m (v x.val)
        have he : gaussianGridCellIndex m (v x.val) = j := x.property
        rwa [he] at hx
      · let y : S := ⟨x.val, gaussianGridCell_subset hL m j x.property.1, x.property.2⟩
        exact ⟨y, gaussianGridCellIndex_eq_of_mem hL x.property.1⟩
      · exact fun x => Subtype.ext (Subtype.ext rfl)
      · exact fun x => Subtype.ext rfl
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      gaussianIntervalZeroCount_eq_halfOpen_of_ne_zero (hω m (j.val+1))]
    rfl
  have hsum (m : ℕ) : gaussianDistinctCellCount L k m ω =
      ∑ j : Fin k ↪ Fin (m+1), ∏ i, Fintype.card {x : S // s m x = j i} := by
    simp only [gaussianDistinctCellCount, hcard]
  refine ⟨fun m => ?_, ?_⟩
  · rw [hsum, ← hcardS]
    exact sum_card_cell_fiber_products_le_descFactorial (s m) k
  · filter_upwards [gaussianGridCellIndex_eventually_injective v hv] with m hm
    rw [hsum, ← hcardS]
    exact sum_card_cell_fiber_products_eq_descFactorial (s m) hm k

theorem tendsto_lintegral_gaussianDistinctCellCount {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    Tendsto (fun m => ∫⁻ ω, (gaussianDistinctCellCount L k m ω : ℝ≥0∞) ∂gaussianCoefficientMeasure)
      atTop (𝓝 (∫⁻ ω, ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ≥0∞)
        ∂gaussianCoefficientMeasure)) := by
  have h := gaussianDistinctCellCount_le_and_eventually_eq_ae hL k
  refine tendsto_lintegral_of_dominated_convergence
    (fun ω => ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ≥0∞))
    (fun m => Measurable.comp (g := fun n : ℕ => (n : ℝ≥0∞)) Measurable.of_discrete
      (measurable_gaussianDistinctCellCount L k m))
    (fun m => h.mono (fun ω hω => by
      change (gaussianDistinctCellCount L k m ω : ℝ≥0∞) ≤
        ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ≥0∞)
      exact_mod_cast hω.1 m))
    (lintegral_gaussianZeroCount_descFactorial_lt_top L k).ne ?_
  filter_upwards [h] with ω hω
  exact tendsto_const_nhds.congr' (hω.2.mono (fun _ hm =>
    congrArg (fun n : ℕ => (n : ℝ≥0∞)) hm.symm))

end KacLimitSet2611
