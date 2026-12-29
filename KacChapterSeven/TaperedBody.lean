import KacChapterSeven.TaperedBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def startSite (R n : ℕ) := (R:ℝ) * Real.log (logHorizon n)
def endSite (D n : ℕ) := Real.log n / 2 - (D:ℝ) * Real.log (logHorizon n)

theorem site_order (R D : ℕ) : ∀ᶠ n in atTop,
    0 ≤ startSite R n ∧ startSite R n ≤ endSite D n := by
  filter_upwards [horizon_log_power 1 ((R:ℝ)+D) (by norm_num : (0:ℝ)<1/2),
    horizon_growth.eventually (eventually_ge_atTop 1)] with n hn h
  unfold startSite endSite
  rw [pow_one] at hn
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h),by linarith only [hn]⟩

theorem startSite_cut {n : ℕ} (h : 10 ≤ logHorizon n) (R : ℕ) :
    Real.tanh (startSite R n) ≤ 1 - 10/(logHorizon n ^ (2*R+2)) := by
  let T := logHorizon n
  have ht : 0 < T := horizon_pos _
  have hs : 0 ≤ startSite R n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  apply (le_abs_self _).trans
  apply (abs_tanh_le_one_sub_exp (le_of_eq (abs_of_nonneg hs))).trans
  apply sub_le_sub_left
  have he : Real.exp (-2*startSite R n) = 1/(T^(2*R)) := by
    rw [neg_mul,Real.exp_neg,← one_div]
    have hr : 2*startSite R n = ((2*R:ℕ):ℝ)*Real.log T := by
      unfold startSite T
      push_cast
      ring
    rw [hr,Real.exp_nat_mul,Real.exp_log ht]
  rw [he,pow_add]
  have hu : 10 ≤ T := h
  change 10/(T^(2*R)*T^2) ≤ _
  field_simp
  nlinarith

theorem tapered_body (R : ℕ) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ n : ℕ, height k ≤ n →
      outP.real {x | x ∈ safeBefore k n ∧ ε * Real.log n <
        (realRootCount (kacPolynomial (tapered n x) n)
          (Icc 0 (Real.tanh (startSite R n))):ℝ)} ≤ δ := by
  let r := 2*R+2
  have hr : 2 ≤ r := by unfold r; omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sampleCount_limit r he).and ((sampleLoss_limit hr hd).and
      (horizon_growth.eventually (eventually_ge_atTop 10))))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop |shift|),
    height_tendsto.eventually (eventually_ge_atTop (N:ℝ))] with k hk hK
  intro n hn
  obtain ⟨hb,hl,ht⟩ := hN n (Nat.cast_le.mp (hK.trans hn))
  let A := logHorizon n ^ r
  have ht' : 1 < logHorizon n := by linarith
  have ha : 1 < A := one_lt_pow₀ ht' (by omega)
  have hA : 2*scale k ≤ A := by
    apply le_trans _ (pow_le_pow_right₀ ht'.le hr)
    nlinarith only [ht,offset_in_window hn]
  letI := outP_probability
  apply le_trans _ hl
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨hx,he'⟩
  by_contra h
  have hv (i : ℕ) (hi : i < sampleCount A) : 1/A < |kacEval (tapered n x) n (samplePoint i)| :=
    lt_of_not_ge fun hh => h (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hh⟩)
  have hp := zero_lt_one.trans ha
  have hz := hv 0 (Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos ha)))
  rw [samplePoint,pow_zero,sub_self,kacEval_zero] at hz
  have hu := abs_pos.mp (lt_trans (by positivity) hz)
  have hmod := tapered_moderate hk hA (Nat.cast_pos.mp ((height_pos _).trans_le hn)) hx
  have hc := sample_cover ha hmod hu (startSite_cut ht R) (fun i hi _ => hv i hi)
  exact he'.not_ge ((Nat.cast_le.mpr hc).trans (by simpa using hb))

end KacChapterSeven
