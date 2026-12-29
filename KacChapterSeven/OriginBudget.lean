import KacChapterSeven.OriginNumerator

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def originRadius (U : ℝ) := Real.exp (-3*originWidth U)

theorem origin_early_anchor (E : Finset ℕ) : ∃ a ≤ E.card, a ∉ E := by
  by_contra! h
  have ht : Finset.range (E.card+1) ⊆ E := fun i hi => h i (by
    have := Finset.mem_range.mp hi
    omega)
  simpa only [Finset.card_range,Nat.not_succ_le_self] using Finset.card_le_card ht

set_option maxHeartbeats 900000 in
theorem origin_budget (ξ α : Path) (hα : ∀ i, |α i| = 1) {s U M : ℝ} {n : ℕ}
    (hu : 1 ≤ U) (hs : s ≤ M) (hM : M ≤ n) (hu' : Real.log M ≤ U)
    (hE : ((originDeletion s n ξ).card:ℝ)+2 ≤ M) :
    (realRootCount (kacPolynomial (fun i => α i*ξ i) n) (Icc 0 (originRadius U)) : ℝ) ≤
      660*M*U^2 := by
  classical
  let E := originDeletion s n ξ
  let X := fun i => α i*ξ i
  obtain ⟨a,ha,ha'⟩ := origin_early_anchor E
  change (E.card:ℝ)+2 ≤ M at hE
  have haM : (a:ℝ)+1 ≤ M := by linarith only [hE,Nat.cast_le (α:=ℝ) |>.mpr ha]
  have han : a ≤ n := by exact_mod_cast (show (a:ℝ) ≤ n by linarith only [hM,haM])
  have hξ (i : ℕ) (hi : i ≤ n) (he : i ∉ E) :
      1/originBand s i ≤ |X i| ∧ |X i| ≤ originBand s i := by
    have hn : ξ i ∉ originException s i := fun h => he (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),h⟩)
    simp only [X, abs_mul, hα,one_mul]
    exact ⟨le_of_not_gt (fun h => hn (Or.inr h)),le_of_not_gt (fun h => hn (Or.inl h))⟩
  have hc := (origin_width_bounds hu).1
  have hb := origin_deleted_bound E X (Real.exp_pos s) (by unfold originBand; positivity :
    0 < 1/originBand s a) han ha' (hξ a han ha').1 hc (Real.exp_pos _)
    (Real.exp_lt_exp.mpr (show -3*originWidth U < -2*originWidth U by linarith))
    (fun i hi he => (hξ i hi he).2)
  let ℓ := ((Finset.range a).filter (fun i => kacEulerEliminate E X i ≠ 0)).card
  have hl : (ℓ:ℝ) ≤ a := by
    exact_mod_cast (Finset.card_filter_le (Finset.range a)
      (fun i => kacEulerEliminate E X i ≠ 0)).trans_eq (Finset.card_range a)
  have hn := origin_numerator (k:=E.card+2) (ℓ:=ℓ) hu hs haM (by linarith only [hl,haM])
    (by push_cast; exact hE) (by omega) hu'
  dsimp only at hb
  rw [←Real.exp_sub, Real.log_exp, show -(-3*originWidth U - -2*originWidth U) =
    originWidth U by ring,div_eq_mul_inv,show (originWidth U)⁻¹=16*U by simp [originWidth]] at hb
  have hb' := Nat.cast_le (α:=ℝ) |>.mpr (realRootCount_Icc_zero_le_Ioc_add_one
    (kacPolynomial X n) (originRadius U))
  rw [Nat.cast_add,Nat.cast_one] at hb'
  have hm : 0 ≤ M := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have ht : M ≤ M*U^2 := le_mul_of_one_le_right hm (one_le_pow₀ hu)
  unfold originRadius at hb' ⊢
  unfold ℓ at hn hl
  change (realRootCount (kacPolynomial X n) _ : ℝ) ≤ _
  linarith only [ht,haM,hE,hl,hb',hb,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ U)]

end KacChapterSeven
