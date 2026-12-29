import KacSecondMomentLimitSet.ColouredBadCountTail
import KacSecondMomentLimitSet.CongruentUnitCells

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

def unitCellColour {N : ℕ} (i : Fin N) : Fin 64 := ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩

theorem congruent_cell_bad_count_exponential_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (N : ℕ) (E : Fin N → Set Ω) {A C D ζ Λ T : ℝ}
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hN : (N : ℝ) ≤ A * T)
    (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ)
    (hSelected : ∀ (m : ℕ) (v : Fin m → Fin N), StrictMono v →
      (∀ i j, (v i).val % 64 = (v j).val % 64) →
      P.real {sample | ∀ i, sample ∈ E (v i)} ≤ C * Real.exp (-Λ * m)) :
    P.real {sample | ζ * T ≤ (((univ : Finset (Fin N)).filter (fun i => sample ∈ E i)).card : ℝ)} ≤
      64 * C * Real.exp (-(D * T)) := by
  classical
  have hCard : ((univ : Finset (Fin N)).card : ℝ) ≤ A * T := by simpa only [card_univ, Fintype.card_fin] using hN
  apply finite_coloured_bad_count_exponential_bound (univ : Finset (Fin N)) E unitCellColour hC hΛ hT hCard hRate
  intro k S hS
  let v := S.orderEmbOfFin rfl
  have hMem (i : Fin S.card) : v i ∈ (univ : Finset (Fin N)).filter (fun j => unitCellColour j = k) :=
    hS (S.orderEmbOfFin_mem rfl i)
  have hMod (i j : Fin S.card) : (v i).val % 64 = (v j).val % 64 := by
    have hi := (mem_filter.mp (hMem i)).2
    have hj := (mem_filter.mp (hMem j)).2
    exact congrArg Fin.val (hi.trans hj.symm)
  have hSubset : {sample | ∀ i ∈ S, sample ∈ E i} ⊆ {sample | ∀ i : Fin S.card, sample ∈ E (v i)} := by
    intro sample hSample i
    exact hSample (v i) (S.orderEmbOfFin_mem rfl i)
  exact (measureReal_mono hSubset).trans (hSelected S.card v v.strictMono hMod)

end KacSecondMomentLimitSet
