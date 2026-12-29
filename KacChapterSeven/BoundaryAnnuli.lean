import KacChapterSeven.MiddleAnnulus

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

open scoped Classical in
def borderIndices (n : ℕ) (ρ a : ℝ) :=
  (Finset.range (rowDepth n)).filter fun p =>
    inAnnulusRange n p ρ ∧ |(p:ℝ)*Real.log 2 - a| ≤ 8*gapTrim n+1

def boundaryAnnuli (L ρ : ℝ) (n : ℕ) := (boundarySites L n).biUnion (borderIndices n ρ)

theorem boundary_valid (L ρ : ℝ) (n : ℕ) (p : ℕ) (hp : p ∈ boundaryAnnuli L ρ n) :
    inAnnulusRange n p ρ := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hp
  exact (Finset.mem_filter.mp ha).2.1

theorem borderIndices_card (n : ℕ) (ρ a : ℝ) (hh : 1 ≤ gapTrim n) :
    ((borderIndices n ρ a).card:ℝ) ≤ 40*gapTrim n := by
  classical
  let S := borderIndices n ρ a
  have h : ∀ j ∈ S, ∀ k ∈ S, (2:ℝ)^j ≤ Real.exp (16*gapTrim n+2)*2^k := by
    intro j hj k hk
    rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_exp,Real.log_pow,Real.log_pow]
    linarith only [(abs_le.mp (Finset.mem_filter.mp hj).2.2).2,
      (abs_le.mp (Finset.mem_filter.mp hk).2.2).1]
  refine (dyadic_span_count _ (Real.one_le_exp_iff.mpr (by linarith)) h).trans ?_
  rw [Real.log_exp]
  linarith

theorem boundary_card (L ρ : ℝ) (n : ℕ) (hh : 1 ≤ gapTrim n) :
    ((boundaryAnnuli L ρ n).card:ℝ) ≤ 200*gapHorizon L n * gapTrim n := by
  unfold boundaryAnnuli
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ (40*gapTrim n) (fun a _ =>
    borderIndices_card n ρ a hh)).trans ?_
  rw [nsmul_eq_mul,←mul_assoc]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (boundarySites_card L n)
  push_cast at hc
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  linarith only [hc,show (1:ℝ) ≤ gapHorizon L n by exact_mod_cast gapHorizon_positive L n]

theorem boundary_budget {L δ : ℝ} (hL : 30 ≤ L) (hd : 0 < δ) (ρ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ((boundaryAnnuli L ρ n).card:ℝ) * Real.log (Real.log n) ≤ δ*Real.log n := by
  filter_upwards [gapUnit_growth.eventually (eventually_ge_atTop 1),
    gapUnit_log 200 hd,(gapHorizon_limit hL).eventually (ge_mem_nhds
      (show 2*rho L < 1 by linarith [(rho_bounds hL).2])),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1]
    with n ha he hp hl hn
  have hw := (div_le_one (Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn))).mp hp
  rw [←gapUnit_power] at hw
  have hu : (gapHorizon L n:ℝ) ≤ gapUnit n^12 := by
    nlinarith only [hw,show 0 ≤ gapUnit n^12 by positivity]
  have hs : 1 ≤ gapTrim n := one_le_pow₀ ha
  calc
    _ ≤ 200 * gapUnit n^12 * gapTrim n * Real.log (Real.log n) := by
      have hv := Real.log_nonneg hl
      exact mul_le_mul_of_nonneg_right ((boundary_card L ρ n hs).trans (by gcongr)) hv
    _ ≤ δ*gapUnit n^23 := by
      unfold gapTrim
      linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ gapUnit n^22 by positivity)]
    _ ≤ _ := by
      rw [←gapUnit_power]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide)) hd.le

end KacChapterSeven
