import KacSecondMomentLimitSet.FiniteColourCounts

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

theorem finite_coloured_bad_count_exponential_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] (F : Finset ι) (E : ι → Set Ω) (c : ι → Fin 64)
    {A C D ζ Λ T : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hT : 0 ≤ T)
    (hCard : (F.card : ℝ) ≤ A * T) (hRate : 64 * (D + A * Real.log 2) ≤ Λ * ζ)
    (hEach : ∀ k : Fin 64, ∀ S ⊆ F.filter (fun i => c i = k),
      P.real {sample | ∀ i ∈ S, sample ∈ E i} ≤ C * Real.exp (-Λ * S.card)) :
    P.real {sample | ζ * T ≤ ((F.filter (fun i => sample ∈ E i)).card : ℝ)} ≤
      64 * C * Real.exp (-(D * T)) := by
  have hEachColour (k : Fin 64) : P.real {sample | (ζ * T) / 64 ≤
      (((F.filter (fun i => c i = k)).filter (fun i => sample ∈ E i)).card : ℝ)} ≤
        C * Real.exp (-(D * T)) := by
    have hCard' : ((F.filter (fun i => c i = k)).card : ℝ) ≤ A * T :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans hCard
    have hRate' : D + A * Real.log 2 ≤ Λ * (ζ / 64) := by nlinarith only [hRate]
    have hh := finite_family_bad_count_exponential_bound (F.filter (fun i => c i = k)) E
      hC hΛ hT hCard' hRate' (hEach k)
    have hArg : (ζ / 64) * T = (ζ * T) / 64 := by ring
    simpa only [hArg] using hh
  calc
    _ ≤ P.real (⋃ k : Fin 64, {sample | (ζ * T) / 64 ≤
        (((F.filter (fun i => c i = k)).filter (fun i => sample ∈ E i)).card : ℝ)}) :=
      measureReal_mono (many_bad_cells_subset_colour_union F E c (ζ * T))
    _ ≤ ∑ k : Fin 64, P.real {sample | (ζ * T) / 64 ≤
        (((F.filter (fun i => c i = k)).filter (fun i => sample ∈ E i)).card : ℝ)} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin 64, C * Real.exp (-(D * T)) := sum_le_sum (fun k _ => hEachColour k)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end KacSecondMomentLimitSet
