import KacChapterSeven.GapGrid
import KacSecondMomentLimitSet.FixedGaussianCellTests
import KacSecondMomentLimitSet.GaussianFiniteFormSubgaussian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def gapNormBad (a M : ℝ) :=
  gaussianUnitDerivativeBad a M ∪ {x | M ≤ |gaussianRegularProcess a x|}

theorem gapNormBad_meas (a M : ℝ) : MeasurableSet (gapNormBad a M) :=
  (measurableSet_gaussianUnitDerivativeBad _ _).union
    (measurableSet_le measurable_const (measurable_gaussianRegularProcess a).abs)

theorem gapNormBad_good {a M : ℝ} {x : Path} (h : x ∉ gapNormBad a M)
    {u : ℝ} (hu : u ∈ Icc a (a+1)) :
    |gaussianRegularProcess u x| ≤ 2*M ∧ |deriv (fun y => gaussianRegularProcess y x) u| ≤ M := by
  have hd (v : ℝ) (hv : v ∈ Icc a (a+1)) :
      |deriv (fun y => gaussianRegularProcess y x) v| ≤ M :=
    le_of_not_gt (fun hh => h (Or.inl ⟨v,hv,Or.inl hh⟩))
  have ha : |gaussianRegularProcess a x| < M := lt_of_not_ge (fun hh => h (Or.inr hh))
  have hm := (abs_nonneg _).trans ha.le
  have hx := (convex_Icc a (a+1)).norm_image_sub_le_of_norm_deriv_le
    (f:=fun y => gaussianRegularProcess y x) (fun v _ =>
      (gaussianRegularProcess_analytic x v (mem_univ _)).differentiableAt)
    (fun v hv => by rw [Real.norm_eq_abs]; exact hd v hv)
    (left_mem_Icc.mpr (by linarith)) hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)] at hx
  refine ⟨?_,hd _ hu⟩
  have hs := hx.trans (mul_le_of_le_one_right hm (by linarith only [hu.2]))
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hs,abs_le.mp ha.le])

theorem gapNorm_tail : ∀ᶠ T : ℝ in atTop, ∀ a : ℝ,
    gaussianCoefficientMeasure.real (gapNormBad a (T^2)) ≤ Real.exp (-(8*T)) := by
  obtain ⟨C,hC,B,hB,h⟩ := exists_gaussianUnitDerivativeBad_measureReal_le
  filter_upwards [eventually_ge_atTop 20,eventually_ge_atTop (9*B),
    eventually_ge_atTop (C+1)] with T hT hT' hc a
  have ht : 0 ≤ T := by linarith
  have hs : HasSubgaussianMGF (gaussianRegularProcess a) 1 gaussianCoefficientMeasure := by
    have he := mgf_gaussianReal (gaussianRegularProcess_standardLaw a).map_eq
    constructor
    · intro t
      by_contra hh
      have hv := he t
      rw [mgf,integral_undef hh] at hv
      exact (Real.exp_pos _).ne hv
    · intro t
      rw [he,zero_mul,zero_add]
  have h1 : gaussianUnitDerivativeBad a (T^2) ⊆ gaussianUnitDerivativeBad a (B*(9*T)) := by
    have hle : B*(9*T) ≤ T^2 := by nlinarith
    rintro x ⟨y,hy,hx|hx⟩
    · exact ⟨y,hy,Or.inl (hle.trans_lt hx)⟩
    · exact ⟨y,hy,Or.inr (hle.trans_lt hx)⟩
  have h2 := subgaussian_abs_tail hs (sq_nonneg T)
  have h3 : -(T^2)^2/(2*((1:NNReal):ℝ)) ≤ -(9*T) := by
    norm_num
    nlinarith [show T ≤ T^2 by nlinarith,show 20 ≤ T^2 by nlinarith]
  refine (measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_mono h1).trans (h _ (by linarith) a))
      (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by norm_num)))).trans ?_)
  rw [←add_mul,show -(8*T) = T + -(9*T) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp T]) (Real.exp_pos _).le

end KacChapterSeven
