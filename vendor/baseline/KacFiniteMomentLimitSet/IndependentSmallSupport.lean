import KacFiniteMomentLimitSet.IndependentSupportSampling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped ENNReal BigOperators

namespace KacFiniteMomentLimitSet

theorem small_nonzero_event_eq_cylinders (n k : ℕ) (b : ℝ) :
    kacFirstSmallNonzeroEvent n k b =
      ⋃ S ∈ (Finset.range n).powerset.filter (fun S => k ≤ (firstKacSupportIndices k S).card),
        ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun j =>
          if j ∈ firstKacSupportIndices k S then {x : ℝ | x≠0 ∧ |x|<b}
          else if j∈S then ({0}ᶜ : Set ℝ) else ({0}ᶜ : Set ℝ)ᶜ) := by
  classical
  let A := Finset.range n
  let T := firstKacSupportIndices k
  let U := ({0}ᶜ : Set ℝ)
  let B := {x : ℝ | x≠0 ∧ |x|<b}
  ext ξ
  constructor
  · rintro ⟨hk,hξ⟩
    let S := kacActiveIndices n ξ
    have hSA : S ⊆ A := Finset.filter_subset _ _
    have hS (j : ℕ) (hj : j∈A) : j∈S ↔ ξ j≠0 := by
      have hj' : j ∈ Finset.range n := hj
      simp only [S,kacActiveIndices,Finset.mem_filter,hj',true_and]
    have hTk : k ≤ (T S).card := by
      change k ≤ (firstKacSupportIndices k S).card
      rw [card_firstKacSupportIndices]
      exact le_min le_rfl hk
    refine mem_iUnion₂.mpr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA,hTk⟩,?_⟩
    intro j hj
    change ξ j ∈ (if j∈T S then B else if j∈S then U else Uᶜ)
    split_ifs with ht hs
    · exact ⟨(hS j hj).mp (firstKacSupportIndices_subset k S ht),hξ j ht⟩
    · exact (hS j hj).mp hs
    · exact fun h => hs ((hS j hj).mpr h)
  · intro h
    obtain ⟨S,hS,hξ⟩ := mem_iUnion₂.mp h
    obtain ⟨hSA,hTk⟩ := Finset.mem_filter.mp hS
    have hAS : S ⊆ A := Finset.mem_powerset.mp hSA
    have hmem (j : ℕ) (hj : j∈A) :
        ξ j ∈ (if j∈T S then B else if j∈S then U else Uᶜ) := hξ j hj
    have he : S = kacActiveIndices n ξ := by
      ext j
      rw [show j∈kacActiveIndices n ξ ↔ j∈A ∧ ξ j≠0 from Finset.mem_filter]
      by_cases hj : j∈A
      · simp only [hj,true_and]
        have hx := hmem j hj
        by_cases hT : j∈T S
        · rw [if_pos hT] at hx
          exact iff_of_true (firstKacSupportIndices_subset k S hT) hx.1
        · rw [if_neg hT] at hx
          by_cases hs : j∈S
          · rw [if_pos hs] at hx
            exact iff_of_true hs hx
          · rw [if_neg hs] at hx
            exact iff_of_false hs hx
      · exact iff_of_false (fun h' => hj (hAS h')) (fun h' => hj h'.1)
    change k ≤ (T S).card at hTk
    change k ≤ (kacActiveIndices n ξ).card ∧
      ∀ j ∈ T (kacActiveIndices n ξ), |ξ j|<b
    rw [←he]
    refine ⟨hTk.trans (card_le_card (firstKacSupportIndices_subset k S)),?_⟩
    intro j hj
    have hx := hmem j (hAS (firstKacSupportIndices_subset k S hj))
    rw [if_pos hj] at hx
    exact hx.2

theorem independent_first_small_nonzero_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (n k : ℕ) (b : ℝ) {q : ℝ≥0∞} (hq : q ≤ 1)
    (hRatio : ∀ j < n, P {ω | X j ω ≠ 0 ∧ |X j ω| < b} ≤ q * P {ω | X j ω ≠ 0}) :
    P ((fun ω i => X i ω) ⁻¹' kacFirstSmallNonzeroEvent n k b) ≤ q ^ k := by
  classical
  have hU : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton _).compl
  have hB : MeasurableSet {x : ℝ | x ≠ 0 ∧ |x| < b} :=
    hU.inter (measurableSet_lt measurable_id.abs measurable_const)
  have h := independent_selected_support_bound X hX hInd (Finset.range n) (firstKacSupportIndices k)
    (fun S _ => firstKacSupportIndices_subset k S) hU hB (fun _ hx => hx.1) hq
    (fun j hj => hRatio j (Finset.mem_range.mp hj)) k
  rw [small_nonzero_event_eq_cylinders]
  convert h using 1
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_pi, Set.mem_iInter, Finset.mem_coe]

end KacFiniteMomentLimitSet
