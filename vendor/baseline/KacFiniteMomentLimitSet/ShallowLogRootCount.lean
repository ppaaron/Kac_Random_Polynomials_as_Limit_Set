import KacLimitSet2611.MeasurableKacRootCounts
import KacLimitSet2611.KacLogCoordinateJets

set_option autoImplicit false

open MeasureTheory Polynomial Set Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

def shallowLogCell (t : ℝ) : Set ℝ :=
  (fun u : ℝ => Real.exp (-u)) '' Icc t (t + t / 1024)

noncomputable def shallowLogRootCount (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  realRootCount (kacPolynomial ξ n) (shallowLogCell t)

theorem shallowLogCell_compact (t : ℝ) : IsCompact (shallowLogCell t) :=
  isCompact_Icc.image (Real.continuous_exp.comp continuous_neg)

theorem measurable_shallowLogRootCount (n : ℕ) (t : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => shallowLogRootCount ξ n t) :=
  measurable_realRootCount_kacPolynomial_of_isCompact n (shallowLogCell_compact t)

set_option maxHeartbeats 1400000 in
theorem exists_ordered_log_root_witness_of_count
    (ξ : ℕ → ℝ) (n m : ℕ) (t : ℝ) (hm : 0 < m)
    (hCount : m ≤ shallowLogRootCount ξ n t) :
    ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ i, z i ∈ Icc t (t + t / 1024)) ∧
      ∀ i, kacLogCoordinateEval ξ n (z i) = 0 := by
  classical
  let f (u : ℝ) := Real.exp (-u)
  let A := {u | u ∈ Icc t (t + t / 1024) ∧ kacLogCoordinateEval ξ n u = 0}
  have hf : Function.Injective f := fun _ _ h => neg_injective (Real.exp_injective h)
  have hEval (u : ℝ) : (kacPolynomial ξ n).IsRoot (f u) ↔ kacLogCoordinateEval ξ n u = 0 := by
    rw [Polynomial.IsRoot, kacPolynomial_eval]
    rfl
  have hMap : f '' A = {y | y ∈ shallowLogCell t ∧ (kacPolynomial ξ n).IsRoot y} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu.1, rfl⟩, (hEval u).mpr hu.2⟩
    · rintro ⟨⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, ⟨hu, (hEval u).mp hy⟩, rfl⟩
  have hP : kacPolynomial ξ n ≠ 0 := by
    intro hZero
    change m ≤ realRootCount (kacPolynomial ξ n) (shallowLogCell t) at hCount
    rw [hZero, realRootCount_zero] at hCount
    omega
  have hCard : shallowLogRootCount ξ n t = A.ncard := by
    rw [shallowLogRootCount, realRootCount_eq_ncard_isRoot hP, ← hMap,
      Set.ncard_image_of_injective A hf]
  rw [hCard] at hCount
  have hFinite : A.Finite := Set.finite_of_ncard_ne_zero (by omega)
  rw [Set.ncard_eq_toFinset_card A hFinite] at hCount
  obtain ⟨S, hS, hSize⟩ := Finset.exists_subset_card_eq hCount
  let z := S.orderEmbOfFin hSize
  have hMem (i : Fin m) : z i ∈ A := hFinite.mem_toFinset.mp (hS (S.orderEmbOfFin_mem hSize i))
  exact ⟨z, z.strictMono, fun i => (hMem i).1, fun i => (hMem i).2⟩

end KacFiniteMomentLimitSet
