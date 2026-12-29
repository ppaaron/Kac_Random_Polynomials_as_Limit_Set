import KacChapterSeven.SeriesProjection
import KacChapterSeven.SparseMoments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

theorem ae_series_abs (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) P)
    (hs : Summable (fun i => ∫ x, ‖X i x‖ ∂P)) :
    ∀ᵐ x ∂P, Summable (fun i => ‖X i x‖) := by
  have hsum : (∫⁻ x, ∑' i, ENNReal.ofReal ‖X i x‖ ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hm i).norm.ennreal_ofReal.aemeasurable)]
    simp_rw [← fun i => ofReal_integral_eq_lintegral_ofReal (hi i).norm
      (ae_of_all P fun x => norm_nonneg (X i x))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun i => (hm i).norm.ennreal_ofReal) hsum] with x hx
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hx.ne

theorem series_integrable (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) P)
    (hs : Summable (fun i => ∫ x, ‖X i x‖ ∂P)) :
    Integrable (fun x => ∑' i, X i x) P := by
  apply memLp_one_iff_integrable.mp
  refine series_memLp le_rfl hm ?_ (fun _ => integral_nonneg fun _ => norm_nonneg _) hs ?_
  · filter_upwards [ae_series_abs hm hi hs] with x hx
    exact hx.of_norm.hasSum.tendsto_sum_nat
  · intro i
    rw [(memLp_one_iff_integrable.mpr (hi i)).eLpNorm_eq_integral_rpow_norm one_ne_zero
      ENNReal.one_ne_top]
    simp

variable [IsProbabilityMeasure P]

theorem variance_summable_necessary (hI : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, MemLp (X i) 2 P)
    (hs : Summable (fun i => ∫ x, ‖X i x‖ ∂P))
    (hS : Integrable (fun x => (∑' i, X i x)^2) P) :
    Summable (fun i => variance (X i) P) := by
  let c := fun i => ∫ x, X i x ∂P
  let Y := fun i x => X i x - c i
  have hxi (i : ℕ) : Integrable (X i) P := (hi i).integrable (by norm_num)
  have hcs : Summable (fun i => ‖c i‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_integral_le_integral_norm _
  have hY : iIndepFun Y P := hI.comp (fun i x => x-c i) fun _ => by fun_prop
  have hy (i : ℕ) : MemLp (Y i) 2 P := (hi i).sub (memLp_const _)
  have h0 (i : ℕ) : (∫ x, Y i x ∂P) = 0 := by
    unfold Y
    rw [integral_sub (hxi _) (integrable_const _)]
    simp [c]
  have hys : Summable (fun i => ∫ x, ‖Y i x‖ ∂P) := by
    apply (hs.add hcs).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro i
    have he := integral_mono (μ := P) ((hy i).integrable (by norm_num)).norm
      ((hxi i).norm.add (integrable_const ‖c i‖)) (fun x => norm_sub_le _ _)
    simp only [Pi.add_apply] at he
    rw [integral_add (hxi i).norm (integrable_const _)] at he
    simpa using he
  have hmem : MemLp (fun x => ∑' i, X i x) 2 P :=
    (memLp_two_iff_integrable_sq (series_integrable hm hxi hs).1).mpr hS
  have hmemY : MemLp (fun x => ∑' i, Y i x) 2 P := by
    refine (hmem.sub (memLp_const (∑' i, c i))).ae_eq ?_
    filter_upwards [ae_series_abs hm hxi hs] with x hx
    exact (hx.of_norm.tsum_sub hcs.of_norm).symm
  refine summable_of_sum_le (c := ∫ x, (∑' i, Y i x)^2 ∂P) (fun _ => variance_nonneg _ _) fun u => ?_
  simp_rw [fun i => variance_eq_integral (hm i).aemeasurable (μ := P)]
  exact series_square_lower hY hy hys hmemY u (fun i _ => h0 i)

end KacChapterSeven
