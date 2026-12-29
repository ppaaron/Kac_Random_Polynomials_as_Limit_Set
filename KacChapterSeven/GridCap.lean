import KacChapterSeven.GridExcess
import KacSecondMomentLimitSet.SecondMomentMicrocellLargeCount

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def gridCap (ρ : ℝ) (n : ℕ) := ⌈ρ*Real.log n/8⌉₊

theorem log_depth_bound {D ρ : ℝ} (hD : 0 < D) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, 16 ≤ ρ*Real.log n ∧ 1 ≤ Real.log (Real.log n) ∧
      D*Real.log (Real.log n) ≤ ρ*Real.log n/8 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(ht.const_mul_atTop hr).eventually (eventually_ge_atTop 16),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    ht.eventually (Real.isLittleO_log_id_atTop.def
      (by positivity : (0:ℝ) < ρ/(8*D)))] with n hn hl hu
  change 16 ≤ ρ*Real.log n at hn
  change 1 ≤ Real.log (Real.log n) at hl
  have hs : 0 ≤ Real.log n := nonneg_of_mul_nonneg_right (by linarith only [hn]) hr
  change ‖Real.log (Real.log n)‖ ≤ ρ/(8*D)*‖Real.log n‖ at hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg (by linarith : 0 ≤
    Real.log (Real.log n))] at hu
  refine ⟨hn,hl,?_⟩
  apply (mul_le_mul_of_nonneg_left hu hD.le).trans
  exact le_of_eq (by field_simp)

theorem grid_card_cap {n H : ℕ} {S : Finset RowIndex} {D ρ K : ℝ}
    (hD : 0 < D) (ht : 0 ≤ Real.log n) (hl : 1 ≤ Real.log (Real.log n))
    (hh : (H:ℝ) ≤ D*Real.log (Real.log n))
    (hs : (S.card:ℝ)*Real.log (Real.log n) ≤ min K (min (ρ/(8*D)) (ρ/4))*Real.log n) :
    (S.card:ℝ) ≤ K * Real.log n ∧ (S.card:ℝ) ≤ ρ*Real.log n/4 ∧
    (∑ _i ∈ S, (H:ℝ)) ≤ ρ*Real.log n/8 := by
  have hc := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) S.card) hl).trans hs
  refine ⟨hc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht),?_,?_⟩
  · apply hc.trans
    rw [←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) ht
  · have h' := hs.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) ht)
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left h' hD.le).trans
    exact le_of_eq (by field_simp)

end KacChapterSeven
