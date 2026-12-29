import KacLimitSet2611.WienerHopfIntervalKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact translation and dilation identities for the actual interval kernel
iterates and their diagonal integrals. No limiting statement is assumed. -/

open MeasureTheory Set

namespace KacLimitSet2611

theorem integral_Icc_translate (f : ℝ → ℝ) (a b c : ℝ) :
    (∫ t in Icc (a+c) (b+c), f t) = ∫ t in Icc a b, f (t+c) := by
  have hm : MeasurableEmbedding (fun t : ℝ => t+c) :=
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have hs : (fun t : ℝ => t+c) ⁻¹' Icc (a+c) (b+c) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc, add_le_add_iff_right]
  have he := hm.setIntegral_map (μ := volume) f (Icc (a+c) (b+c))
  rw [map_add_right_eq_self, hs] at he
  exact he

theorem whIntervalKernel_translate (a b c : ℝ) (n : ℕ) (x y : ℝ) :
    whIntervalKernel (a+c) (b+c) n (x+c) (y+c) =
      whIntervalKernel a b n x y := by
  induction n generalizing x y with
  | zero => simp only [whIntervalKernel_zero, add_sub_add_right_eq_sub]
  | succ n ih =>
      rw [whIntervalKernel_succ, integral_Icc_translate, whIntervalKernel_succ]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by
        dsimp only
        rw [ih, add_sub_add_right_eq_sub])

theorem whIntervalKernel_centered_eq (L u : ℝ) (n : ℕ) :
    whIntervalKernel (-L*u) (L*(1-u)) n 0 0 =
      whPowerKernel L n (L*u) (L*u) := by
  have he := whIntervalKernel_translate (-L*u) (L*(1-u)) (L*u) n 0 0
  have ha : -L*u+L*u = 0 := by ring
  have hb : L*(1-u)+L*u = L := by ring
  simpa only [ha,hb,zero_add,whPowerKernel_eq_interval] using he.symm

theorem continuous_whIntervalKernel_centered (L : ℝ) (n : ℕ) :
    Continuous (fun u : ℝ => whIntervalKernel (-L*u) (L*(1-u)) n 0 0) := by
  simp_rw [whIntervalKernel_centered_eq]
  exact (continuous_whPowerKernel L n).comp
    ((continuous_const.mul continuous_id).prodMk (continuous_const.mul continuous_id))

theorem integral_Icc_dilate (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L) :
    (∫ u in Icc (0:ℝ) 1, f (L*u)) = (∫ x in Icc (0:ℝ) L, f x)/L := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le hL.le]
  have he := intervalIntegral.integral_comp_mul_left f hL.ne' (a := 0) (b := 1)
  simpa only [mul_zero,mul_one,smul_eq_mul,div_eq_mul_inv,mul_comm] using he

theorem whWindowPowerMoment_normalized_eq (L : ℝ) (hL : 0 < L) (n : ℕ) :
    whWindowPowerMoment L n/L =
      ∫ u in Icc (0:ℝ) 1, whIntervalKernel (-L*u) (L*(1-u)) n 0 0 := by
  simp_rw [whIntervalKernel_centered_eq]
  exact (integral_Icc_dilate (fun x => whPowerKernel L n x x) L hL).symm

end KacLimitSet2611
