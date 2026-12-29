import KacChapterSeven.JetDecay

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def trimRate (Q : ℕ) := 4*((jetExponent (Q+1)+Q+1:ℕ):ℝ)

theorem trim_depth {Q : ℕ} {T H : ℝ} (ht : 22 ≤ T)
    (hh : trimRate Q * Real.log T ≤ H) :
    20*T+2 ≤ Real.exp (H/2) ∧ T ^ jetExponent (Q+1) * Real.exp (-(H/4)) ≤ (T^(Q+1))⁻¹ := by
  let d := jetExponent (Q+1)
  have hp : 0 < T := by linarith
  have he : T^(d+Q+1) ≤ Real.exp (H/4) := by
    rw [←Real.exp_log hp]
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    change 4*((d+Q+1:ℕ):ℝ)*Real.log T ≤ H at hh
    linarith
  have hu : T^2 ≤ Real.exp (H/4) := (pow_le_pow_right₀ (by linarith : 1 ≤ T)
    (show 2 ≤ d+Q+1 by unfold d jetExponent; omega)).trans he
  have hs : 0 ≤ H := by
    have hg := Real.log_nonneg (show 1 ≤ T by linarith)
    unfold trimRate at hh
    exact le_trans (by positivity) hh
  refine ⟨(show 20*T+2 ≤ T^2 by nlinarith).trans
    (hu.trans (Real.exp_le_exp.mpr (by linarith))),?_⟩
  rw [Real.exp_neg,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity),
    one_mul,←pow_add,←add_assoc]
  exact he

theorem gap_jet_small {L H : ℝ} {n k Q : ℕ} {u : ℝ} (hL : 30 ≤ L)
    (hH : 2 ≤ H) (hn : 2 ≤ n) (ht : 100000 ≤ Real.log n)
    (he : 1+9*third (gaussianReal 0 1) ≤ Real.log n)
    (hk : width k ≤ Real.log n) (hh : trimRate Q * Real.log (Real.log n) ≤ H)
    (hu : gapInterior L H n k u) :
    gapJetCost L H (Q+1) n k u ≤ fineError Q (Real.log n)/16 := by
  let T := Real.log n
  have h₀ : 100000 ≤ T := ht
  have ht₁ : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  let d := jetExponent (Q+1)
  have hD := trim_depth (by linarith : 22 ≤ T) hh
  have hs : segmentCost L H (Q+1) n k * Real.exp (-u) ≤ 66 * (T^(Q+1))⁻¹ := by
    apply (segment_decay hL (by linarith) hn (by linarith) he hk hu).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hD.2 (by norm_num)
  have ht' : T^2 ≤ T^d := pow_le_pow_right₀ ht₁ (by unfold d jetExponent; omega)
  have hv : Real.exp (-u) * T^2 ≤ (T^(Q+1))⁻¹ := by
    rw [mul_comm]
    exact (mul_le_mul ht' (Real.exp_le_exp.mpr (by linarith [gapStart_pos hL k,hu.1]))
      (Real.exp_pos _).le (by positivity)).trans hD.2
  have ha : (n:ℝ)⁻¹ ≤ (T^(Q+1))⁻¹ := by
    have hz : H/4 ≤ T := by
      have hx : gapStart L k+2*H ≤ T := hu.live.trans (min_le_right _ _)
      linarith [gapStart_pos hL k]
    refine le_trans ?_ hD.2
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ ht₁))
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      ((Real.exp_le_exp.mpr hz).trans_eq (Real.exp_log (by positivity)))
  have hc : (logHorizon n ^ (Q+1))⁻¹ ≤ (T^(Q+1))⁻¹ := by
    have h := horizon_pos n
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_left₀ hp.le (horizon_compare hn).1 _)
  have hb : 1600 * (T^(Q+1))⁻¹ ≤ fineError Q T/16 := by
    unfold fineError
    rw [pow_succ]
    field_simp
    linarith
  refine le_trans ?_ hb
  unfold gapJetCost segmentError gapSlope
  change 10*_ * T^2 + (_ + (14*_ * _ + 280* (2*_))) + _ ≤ _
  linarith only [hv,hs,ha,hc,show 0 ≤ (T^(Q+1))⁻¹ by positivity]

end KacChapterSeven
