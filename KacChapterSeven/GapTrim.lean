import KacChapterSeven.WindowTotal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapUnit (n : ℕ) := (Real.log n)^(1/24:ℝ)
def gapTrim (n : ℕ) := (gapUnit n)^10

theorem gapUnit_growth : Tendsto gapUnit atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp tendsto_log_natCast_atTop

theorem gapUnit_power (n : ℕ) : gapUnit n ^ 24 = Real.log n := by
  rw [gapUnit,←Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
  norm_num

theorem gapUnit_log (B : ℝ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, B*Real.log (Real.log n) ≤ η*gapUnit n := by
  have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).const_mul_left B
  filter_upwards [tendsto_log_natCast_atTop.eventually (h0.bound he)] with n hn
  simp only [Real.norm_eq_abs] at hn
  have h : 0 ≤ gapUnit n := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  exact (le_abs_self _).trans ((show _ ≤ η*|gapUnit n| from hn).trans_eq
    (by rw [abs_of_nonneg h]))

theorem gap_cells_trim {L : ℝ} (hL : 30 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ k < gapHorizon L n, (gapCells L k:ℝ) ≤ gapUnit n^13 := by
  have hr := (rho_bounds hL).2
  filter_upwards [(gapHorizon_limit hL).eventually (ge_mem_nhds (show 2*rho L < 1 by linarith)),
    gapUnit_growth.eventually (eventually_ge_atTop (2*L)),eventually_gt_atTop 1]
    with n hh ha hn k hk
  have ht := (div_le_one (Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n))).mp hh
  rw [← gapUnit_power] at ht
  have hw : width k ≤ gapUnit n^12 := by
    apply le_trans (show width k ≤ (gapHorizon L n:ℝ) by unfold width; exact_mod_cast hk)
    have he : 0 ≤ gapUnit n^12 := by positivity
    nlinarith only [ht,he]
  have hl : 0 < L := by linarith
  have hw' := width_pos k
  exact (Nat.floor_le (by positivity : 0 ≤ 2*L*width k)).trans
    ((mul_le_mul ha hw hw'.le (by linarith)).trans_eq (by ring))

theorem gap_trim_budget {L η : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hη : 0 < η) (Q : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ gapTrim n ∧ trimRate Q * Real.log (Real.log n) ≤ gapTrim n ∧
      ∀ z, GapApprox m b L (gapTrim n) η Q n z → validMarks (byLayer (gapSplice L (gapTrim n) n z)) →
        windowMass m b L (gapTrim n) n z * Real.log (Real.log n) ≤ 2*η*Real.log n := by
  filter_upwards [gap_cells_trim hL, gapUnit_log 1104000 hη,
    gapUnit_log (trimRate Q) zero_lt_one,
    gapUnit_log ((Q:ℝ)+3) (by norm_num : (0:ℝ) < 1/2),
    gapUnit_growth.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 16)] with n hc hd ht hr ha hn hl
  have h1 : 1 ≤ gapUnit n := by linarith
  have h2 := le_self_pow₀ h1 (by decide : 10 ≠ 0)
  refine ⟨ha.trans h2,ht.trans (by rw [one_mul]; exact h2),fun z hz hv => ?_⟩
  exact hz.window_total hp hL hn hl hv h1 hc (by unfold transitionLevel; linarith) hd

end KacChapterSeven
