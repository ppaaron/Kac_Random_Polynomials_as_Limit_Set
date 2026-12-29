import KacChapterSeven.FreshLimits

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem gaussian_base_noise {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (r : ℕ) :
    IntervalNoise (markSpaceLaw m) (truncatedCoeff b r) (1/4) (1/2) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  have h : IntervalNoise (gaussianReal 0 1) id (1/4) (1/2) := by
    intro z
    apply (standard_interval_density (z-1/4) (z+1/4) (by linarith)).trans
    apply ENNReal.ofReal_le_ofReal
    linarith
  let Y := fun z => ∑ j ∈ Finset.range r, Z b j z
  have hy : Measurable Y := Finset.measurable_sum _ (fun j _ => Z_meas b j)
  have hx := h.transfer measurable_id (measurePreserving_fst (μ:=gaussianReal 0 1) (ν:=marks m))
  exact hx.shift measurable_fst (hy.comp measurable_snd)
    (indepFun_prod (μ:=gaussianReal 0 1) (ν:=marks m) measurable_id hy)

theorem scale_one {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) : scaleSD m b 1 = 1 := by
  have hz : layerCut m 1 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (s:={i | (1:ℝ) < m i}) (by
      change 1 < m 0
      linarith [hm 0]))
  rw [scaleSD,hz]
  have h := prefix_variance hm b 0
  rw [Finset.sum_range_zero,add_zero] at h
  nlinarith [prefixSD_pos hm b 0]

theorem shallow_scale {m b : Path} {L T x h γ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hT : 3 ≤ T) (hx : 1 ≤ x) (hu : x ≤ T^12) (hγ : 0 < γ)
    (hh : 2*jetFloor L γ T ≤ h) :
    scaleSD m b x ≤ Real.exp (γ*h/4) := by
  have h := scaleSD_growth hp hL zero_lt_one hx
  rw [scale_one (all_scales hp (by linarith)),one_mul,Real.log_one,sub_zero] at h
  apply h.trans
  rw [Real.exp_le_exp]
  have h₁ : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have h₂ := Real.log_le_log (zero_lt_one.trans_le hx) hu
  rw [Real.log_pow] at h₂
  push_cast at h₂
  unfold jetFloor at hh
  rw [← mul_div_assoc,div_le_iff₀ hγ] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L+1 by linarith),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L+1 by linarith),hL]

end KacChapterSeven
