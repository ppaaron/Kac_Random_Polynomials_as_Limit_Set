import KacChapterSeven.BandAverage
import KacChapterSeven.InwardChernoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapHorizon (L : ℝ) (n : ℕ) := ⌊Real.sqrt (2*rho L*Real.log n)⌋₊+1

theorem gapHorizon_positive (L : ℝ) (n : ℕ) : 0 < gapHorizon L n := Nat.succ_pos _

theorem gapHorizon_growth {L : ℝ} (hL : 30 ≤ L) : Tendsto (gapHorizon L) atTop atTop := by
  have hr := (rho_bounds hL).1
  exact (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_log_natCast_atTop.const_mul_atTop
      (by positivity : 0 < 2*rho L))))

theorem gapHorizon_limit {L : ℝ} (hL : 30 ≤ L) :
    Tendsto (fun n : ℕ => (gapHorizon L n:ℝ)^2 / Real.log n) atTop (𝓝 (2*rho L)) := by
  have hr := (rho_bounds hL).1
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_log_natCast_atTop.const_mul_atTop
      (by positivity : 0 < 2*rho L))
  have h := (((tendsto_nat_floor_div_atTop.comp ht).add (tendsto_inv_atTop_zero.comp ht)).pow
    2).const_mul (2*rho L)
  rw [add_zero,one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
  have hs : 0 < 2*rho L*Real.log n := by positivity
  simp only [Function.comp_apply,gapHorizon,Nat.cast_add,Nat.cast_one,←one_div,
    ←add_div,div_pow,Real.sq_sqrt hs.le]
  field_simp

theorem gapHorizon_sum {L : ℝ} (hL : 30 ≤ L) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (gapHorizon L n), width k) / Real.log n)
      atTop (𝓝 (rho L)) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (gapHorizon_growth hL)
  have hu := (((gapHorizon_limit hL).mul
    ((tendsto_inv_atTop_zero.comp ht).const_add 1))).div_const 2
  rw [add_zero,mul_one,mul_div_cancel_left₀ _ (by norm_num)] at hu
  apply hu.congr
  intro n
  have h := gapHorizon_positive L n
  simp only [Function.comp_apply,sum_width]
  field_simp

theorem gapHorizon_covers {L : ℝ} (hL : 30 ≤ L) {k n : ℕ}
    (h : clusterTime L k ≤ Real.log n) : k < gapHorizon L n := by
  have hr := (rho_bounds hL).1
  have he : 2*rho L*((4.1+4*L)/2)=1 := by
    have : 0 < 4*L+4.1 := by linarith
    unfold rho
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*rho L by positivity)
  unfold clusterTime at hh
  have hl : (k:ℝ)^2 ≤ 2*rho L*Real.log n := by
    linarith only [hh,hr,congrArg (fun t => t*((k:ℝ)*(k+1))) he,Nat.cast_nonneg (α:=ℝ) k]
  exact Nat.lt_succ_of_le (Nat.le_floor (Real.le_sqrt_of_sq_le hl))

end KacChapterSeven
