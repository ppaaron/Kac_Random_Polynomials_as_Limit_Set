import KacChapterSeven.Laws

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem exp_ge_quadratic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x^2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem scale_geometric (k : ℕ) : 4^k ≤ scale k := by
  induction k with
  | zero => norm_num [scale]
  | succ k ih =>
    have hx := (show 0 < (4:ℝ)^k by positivity).trans_le ih
    rw [pow_succ, scale]
    have h1 := exp_ge_quadratic hx.le
    have h2 := exp_ge_quadratic (Real.exp_pos (scale k)).le
    have h3 := Real.add_one_le_exp (scale k)
    nlinarith [sq_nonneg (scale k - 1), sq_nonneg (Real.exp (scale k) - 2)]

theorem scale_one_le (k : ℕ) : 1 ≤ scale k :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)).trans (scale_geometric k)

theorem scale_tendsto : Tendsto scale atTop atTop :=
  tendsto_atTop_mono scale_geometric (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem alpha_pos : 0 < alpha := by norm_num [alpha]

def weight (x : ℝ) : ℝ := 1 + |x|

theorem weight_nn (x : ℝ) : 0 ≤ weight x := by unfold weight; positivity

theorem weight_integrable_interval (a b : ℝ) :
    Integrable weight (volume.restrict (Icc a b)) :=
  (show Continuous weight by unfold weight; fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem symPart_le (a : ℝ) :
    symmetricPart a ≤ volume.restrict (Icc (-a) a) := by
  unfold symmetricPart
  refine (withDensity_mono (g := 1) ?_).trans_eq withDensity_one
  filter_upwards with x
  change ENNReal.ofReal _ ≤ 1
  apply ENNReal.ofReal_le_one.mpr
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp)
    (by linarith only [alpha_pos])

theorem symmetric_weight_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (∫ x, weight x ∂symmetricPart a) ≤ 2*b + 2*a*b^(-alpha) := by
  let f := (Icc (-b) b).indicator (fun _ => (1:ℝ))
  have hi : Integrable f (volume.restrict (Icc (-a) a)) :=
    (integrable_const _).indicator measurableSet_Icc
  have hi' : Integrable (fun x : ℝ => (1 + |x|)^(-alpha)) (volume.restrict (Icc (-a) a)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr alpha_pos.le)
  have he (x : ℝ) :
      (ENNReal.ofReal ((1 + |x|)^(-(1+alpha)))).toReal • weight x =
        (1+|x|)^(-alpha) := by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, weight, ← Real.rpow_add_one (by positivity)]
    ring_nf
  rw [symmetricPart, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [he]
  calc
    _ ≤ ∫ x in Icc (-a) a, f x + b^(-alpha) := by
      apply integral_mono hi' (hi.add (integrable_const _))
      intro x
      change _ ≤ f x + _
      by_cases hx : |x| ≤ b
      · rw [show f x = 1 from Set.indicator_of_mem (show x ∈ Icc (-b) b from abs_le.mp hx) _]
        exact le_add_of_le_of_nonneg
          (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr alpha_pos.le))
          (by positivity)
      · rw [show f x = 0 from Set.indicator_of_notMem (show x ∉ Icc (-b) b from mt abs_le.mpr hx) _, zero_add]
        exact Real.rpow_le_rpow_of_nonpos hb (by linarith) (neg_nonpos.mpr alpha_pos.le)
    _ ≤ _ := by
      rw [integral_add hi (integrable_const _), setIntegral_indicator measurableSet_Icc,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
        Real.volume_real_Icc, max_eq_left (by linarith)]
      have hm := measureReal_mono (μ := (volume : Measure ℝ))
        (inter_subset_right (s := Icc (-a) a) (t := Icc (-b) b)) (by simp [Real.volume_Icc])
      rw [Real.volume_real_Icc, max_eq_left (by linarith)] at hm
      linarith

end KacChapterSeven
