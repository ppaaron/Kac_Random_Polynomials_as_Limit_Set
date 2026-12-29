import KacChapterSeven.OrdinaryEstimate
import KacFiniteMomentLimitSet.FiniteFilterRootWitness
import KacFiniteMomentLimitSet.ShallowLogRootCount

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def groupLength (M : ℕ) := Real.exp (4.1*M)

def groupWindow (m : Path) (L : ℝ) (M i : ℕ) := Icc (L / m i) (L * groupLength M / m i)

theorem groupBand_eq {m : Path} {L : ℝ} (M i : ℕ) (hm : 0 < m i) (hL : 0 < L) :
    groupBand m L M i = (fun t : ℝ => Real.exp (-t)) '' groupWindow m L M i := by
  have ha : Real.exp (-(Real.log (m i)-Real.log L)) = L / m i := by
    rw [neg_sub,Real.exp_sub,Real.exp_log hm,Real.exp_log hL]
  have hb : Real.exp (-(Real.log (m i)-Real.log L-4.1*M)) = L*groupLength M/m i := by
    rw [neg_sub,sub_eq_add_neg,Real.exp_add,ha,groupLength]; ring
  ext y
  constructor
  · rintro ⟨t,⟨ht,hu⟩,rfl⟩
    refine ⟨Real.exp (-t),⟨?_,?_⟩,rfl⟩
    · rw [←ha,Real.exp_le_exp]; linarith
    · rw [←hb,Real.exp_le_exp]; linarith
  rintro ⟨w,⟨hw,hv⟩,rfl⟩
  have hp : 0 < w := (div_pos hL hm).trans_le hw
  rw [←ha,←Real.le_log_iff_exp_le hp] at hw
  rw [←hb,←Real.log_le_iff_le_exp hp] at hv
  refine ⟨-Real.log w,⟨by linarith,by linarith⟩,?_⟩
  rw [logPoint,neg_neg,Real.exp_log hp]

theorem group_root_witness
    (ξ : ℕ → ℝ) (n m : ℕ) (a b : ℝ) (hm : 0 < m)
    (hCount : m ≤ realRootCount (kacPolynomial ξ n) ((fun t : ℝ => Real.exp (-t)) '' Icc a b)) :
    ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ i, z i ∈ Icc a b) ∧
      ∀ i, kacLogCoordinateEval ξ n (z i) = 0 := by
  classical
  let f (u : ℝ) := Real.exp (-u)
  let A := {u | u ∈ Icc a b ∧ kacLogCoordinateEval ξ n u = 0}
  have hf : Function.Injective f := fun _ _ h => neg_injective (Real.exp_injective h)
  have hEval (u : ℝ) : (kacPolynomial ξ n).IsRoot (f u) ↔ kacLogCoordinateEval ξ n u = 0 := by
    rw [Polynomial.IsRoot, kacPolynomial_eval]
    rfl
  have hMap : f '' A = {y | y ∈ (fun t : ℝ => Real.exp (-t)) '' Icc a b ∧ (kacPolynomial ξ n).IsRoot y} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu.1, rfl⟩, (hEval u).mpr hu.2⟩
    · rintro ⟨⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, ⟨hu, (hEval u).mp hy⟩, rfl⟩
  have hP : kacPolynomial ξ n ≠ 0 := by
    intro hZero
    rw [hZero, realRootCount_zero] at hCount
    omega
  have hCard : realRootCount (kacPolynomial ξ n) ((fun t : ℝ => Real.exp (-t)) '' Icc a b) = A.ncard := by
    rw [realRootCount_eq_ncard_isRoot hP, ← hMap,
      Set.ncard_image_of_injective A hf]
  rw [hCard] at hCount
  have hFinite : A.Finite := Set.finite_of_ncard_ne_zero (by omega)
  rw [Set.ncard_eq_toFinset_card A hFinite] at hCount
  obtain ⟨S, hS, hSize⟩ := Finset.exists_subset_card_eq hCount
  let z := S.orderEmbOfFin hSize
  have hMem (i : Fin m) : z i ∈ A := hFinite.mem_toFinset.mp (hS (S.orderEmbOfFin_mem hSize i))
  exact ⟨z, z.strictMono, fun i => (hMem i).1, fun i => (hMem i).2⟩

end KacChapterSeven
