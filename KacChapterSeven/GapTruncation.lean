import KacChapterSeven.GapCellSums
import KacChapterSeven.FiniteJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem gap_series_tail {n m : ℕ} (hn : 11 ≤ n) (hm : m ≤ n) {u : ℝ}
    (hu : 0 ≤ u) (hu' : 2*u ≤ Real.log n)
    (hd : 20 * Real.log n ≤ m * Real.exp (-(2*u)))
    {x : Path} (hx : ∀ j : ℕ, |x j| ≤ (n:ℝ)^10*((j:ℝ)+1)) :
    JetClose (kacSechPowerSeries x) (kacSechEval x m) u (n:ℝ)⁻¹ := by
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have ho : 1 ≤ (n:ℝ) := by linarith
  let r := 1 - Real.exp (-(2*u))
  have hr : 0 ≤ r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hr' : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht : |Real.tanh u| ≤ r := by
    simpa only [neg_mul] using abs_tanh_le_one_sub_exp (le_of_eq (abs_of_nonneg hu))
  have he : 1 / (1-r) ≤ (n:ℝ) := by
    rw [show 1-r = Real.exp (-(2*u)) by unfold r; ring,one_div,←Real.exp_neg,neg_neg]
    exact (Real.exp_le_exp.mpr hu').trans_eq (Real.exp_log hp)
  have hrm : r^m ≤ ((n:ℝ)^20)⁻¹ := by
    apply (pow_le_pow_left₀ hr (Real.one_sub_le_exp_neg _) m).trans
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
    have h : (n:ℝ)^20 = Real.exp (20 * Real.log n) := by
      simpa only [Nat.cast_ofNat,Real.exp_log hp] using (Real.exp_nat_mul (Real.log n) 20).symm
    rw [h]
    exact Real.exp_le_exp.mpr hd
  have hrm' : r^(m+1) ≤ ((n:ℝ)^20)⁻¹ := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hr'.le).trans hrm
  have hm' : (m:ℝ)+2 ≤ 2*n := by linarith [show (m:ℝ) ≤ n by exact_mod_cast hm]
  let V := (n:ℝ)^10 * r^(m+1) * (((m:ℝ)+2)/(1-r) + r/(1-r)^2)
  let D := (n:ℝ)^10 * ((m:ℝ)+2)^2 * r^m * (2 / (1-r)^3)
  have hrp : 0 < 1-r := by linarith
  have hv : V ≤ 3*((n:ℝ)^5)⁻¹ := by
    unfold V
    rw [div_eq_mul_inv,div_eq_mul_inv r,← inv_pow,←one_div (1-r)]
    calc
      _ ≤ (n:ℝ)^10 * ((n:ℝ)^20)⁻¹ * (2*n*n + 1*n^2) := by gcongr
      _ ≤ _ := by field_simp; nlinarith [one_le_pow₀ ho (n:=3)]
  have hd' : D ≤ 8*((n:ℝ)^5)⁻¹ := by
    unfold D
    rw [div_eq_mul_inv,← inv_pow,←one_div (1-r)]
    calc
      _ ≤ (n:ℝ)^10 * (2*n)^2 * ((n:ℝ)^20)⁻¹ * (2*n^3) := by gcongr
      _ = _ := by field_simp; ring
  have hb : V+D ≤ (n:ℝ)⁻¹ := by
    refine (add_le_add hv hd').trans ?_
    field_simp
    norm_num
    exact hn'.trans (le_self_pow₀ ho (by decide : 4 ≠ 0))
  have hj := kacSechPowerSeries_value_deriv_sub_le m (by positivity) hr hr' ht hx
  have hD : 0 ≤ D := by unfold D; positivity
  exact ⟨hj.1.trans ((le_add_of_nonneg_right hD).trans hb),hj.2.trans hb⟩

end KacChapterSeven
