import KacChapterSeven.SimultaneousMarks
import KacChapterSeven.OutwardReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def NetGain (c q u v t : ℝ) := (1/π+c-2*t)*q - 12*t + 0.0019982*(500*(v-u))

theorem choose_gain (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ q r u v t : ℝ, 1/2 < q ∧ q < r ∧ 0.99 < r ∧ r < fraction ∧
      fraction < u ∧ u < v ∧ v < 1 ∧ 0 < t ∧ shortGain c - ε < NetGain c q u v t := by
  let f (t : ℝ) := NetGain c (fraction-t) (fraction+t) (1-t) t
  have h : shortGain c - ε < f 0 := by
    unfold f NetGain shortGain fraction
    simp only [div_eq_mul_inv]
    linarith only [he]
  have h' : Continuous f := by unfold f NetGain; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := h'.continuousWithinAt
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := ((ht.eventually (lt_mem_nhds h)).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
        (by norm_num : (0:ℝ) < 1/1000000))))).exists
  refine ⟨fraction-t,fraction-t/2,fraction+t,1-t,t,?_,?_,?_,?_,?_,?_,?_,?_,ht₁⟩ <;>
    (try unfold fraction) <;> linarith

theorem gain_comparison {c q u v t ε : ℝ} (hq : 0 < q) (ht : 0 < t)
    (h : shortGain c - ε < NetGain c q u v t) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K ≤ n → n < 2*K →
      (shortGain c - ε)*Real.log K ≤
      (1/π+c-2*t)*shortLength q K - 6*t*Real.log n + 0.0019982*gridSize u v K := by
  have hl := (((shortLength_limit hq).const_mul (1/π+c-2*t)).sub_const (12*t)).add
    ((tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop).const_sub (500*(v-u)) |>.const_mul
      0.0019982)
  rw [sub_zero] at hl
  filter_upwards [hl.eventually (lt_mem_nhds h),eventually_ge_atTop 2] with K hh hk n hn hn'
  have hp := Real.log_pos (by exact_mod_cast (show 1 < K by omega) : (1:ℝ)<K)
  dsimp only [Pi.add_apply,Function.comp_apply] at hh
  have hv := mul_lt_mul_of_pos_right hh hp
  rw [add_mul,sub_mul _ (12*t),mul_assoc _ (shortLength q K / Real.log K),div_mul_cancel₀ _ hp.ne',
    mul_assoc 0.0019982,sub_mul _ (Real.log K)⁻¹,
    inv_mul_cancel₀ hp.ne'] at hv
  have hj : 500*(v-u)*Real.log K < (gridSize u v K:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [hj,hv,mul_le_mul_of_nonneg_left (log_window hk hn hn').2 ht.le]

end KacChapterSeven
