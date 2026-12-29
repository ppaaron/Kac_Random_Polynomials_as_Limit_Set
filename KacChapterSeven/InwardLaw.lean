import KacChapterSeven.ClusterSummability
import KacChapterSeven.SeriesVariance
import KacChapterSeven.SparseLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def markSum (b : ℕ → ℝ) (x : MarkPath) : ℝ := ∑' i, Z b i x

theorem mark_integrable {m b : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i) (i : ℕ) :
    Integrable (Z b i) (marks m) := by
  letI := marks_prob hm
  exact (Z_mem hm b i).integrable (by norm_num)

variable {m b : ℕ → ℝ} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
include hp hL

theorem marks_abs_ae :
    ∀ᵐ w ∂markSpaceLaw m, Summable (fun i => |markTerm b w i|) := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  have ha := ae_series_abs (Z_meas b) (mark_integrable hm) (marks_norm_summable hp hL)
  exact (measurePreserving_snd (μ := gaussianReal 0 1) (ν := marks m)).quasiMeasurePreserving.ae ha

theorem mark_sum_integrable : Integrable (markSum b) (marks m) :=
  series_integrable (Z_meas b) (mark_integrable (all_scales hp (by linarith)))
    (marks_norm_summable hp hL)

theorem mark_sum_centered : (∫ x, markSum b x ∂marks m) = 0 := by
  have hm := all_scales hp (by linarith)
  have ht := (hasSum_integral_of_summable_integral_norm
    (mark_integrable (b := b) hm) (marks_norm_summable hp hL)).tendsto_sum_nat
  have hz (n : ℕ) : (∑ i ∈ Finset.range (firstLayer n), ∫ x, Z b i x ∂marks m) = 0 := by
    rw [sum_blocks]
    apply Finset.sum_eq_zero
    intro k _
    simp_rw [Z_mean hm, ← Finset.mul_sum,block_balance hp k hm,mul_zero]
  exact tendsto_nhds_unique (ht.comp first_strict.tendsto_atTop)
    (tendsto_const_nhds.congr fun n => (hz n).symm)

theorem mark_variance_diverges : ¬ Summable (V m b) := by
  intro hs
  have hm := all_scales hp (by linarith)
  have hlow (k : ℕ) : (k:ℝ) ≤ sd m b k ^ 2 := by
    induction k with
    | zero => simp [sq_nonneg]
    | succ k ih =>
      push_cast
      exact (add_le_add_left ih 1).trans (sd_lower_step hp (by linarith) k)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 + ∑' i, V m b i)
  have hb := hlow k
  rw [sd,prefix_variance hm] at hb
  exact hk.not_ge (hb.trans (add_le_add_right (hs.sum_le_tsum _
    (fun _ _ => variance_nonneg _ _)) _))

theorem mark_sum_infinite : ¬ Integrable (fun x => markSum b x ^ 2) (marks m) := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  intro he
  exact mark_variance_diverges hp hL (variance_summable_necessary
    (Z_indep hm b) (Z_meas b) (Z_mem hm b) (marks_norm_summable hp hL) he)

theorem inward_convolution :
    inwardLaw m b = Measure.conv (gaussianReal 0 1) ((marks m).map (markSum b)) := by
  letI := marks_prob (all_scales hp (by linarith))
  exact law_gaussian_plus (mark_sum_integrable hp hL).aemeasurable

theorem inward_heavy : HeavyLaw (inwardLaw m b) := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  have hi := mark_sum_integrable hp hL
  letI := Measure.isProbabilityMeasure_map hi.aemeasurable
  have hg : Integrable (fun w : MarkSpace => w.1) (markSpaceLaw m) :=
    ((IsGaussian.memLp_id (gaussianReal 0 1) 1 (by norm_num)).comp_measurePreserving
      (measurePreserving_fst (ν := marks m))).integrable le_rfl
  have hs : Integrable (fun w : MarkSpace => markSum b w.2) (markSpaceLaw m) :=
    ((measurePreserving_snd (μ := gaussianReal 0 1) (ν := marks m)).integrable_comp hi.1).mpr hi
  have hadd : Integrable (fun w : MarkSpace => w.1 + markSum b w.2) (markSpaceLaw m) := hg.add hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [inward_convolution hp hL]
    infer_instance
  · rw [inward_convolution hp hL, Measure.conv_comm]
    exact Measure.conv_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  · exact (integrable_map_measure (by fun_prop) hadd.aemeasurable).mpr hadd
  · change (∫ x : ℝ, x ∂(markSpaceLaw m).map (fun w => w.1 + markSum b w.2)) = 0
    rw [integral_map hadd.aemeasurable (by fun_prop), integral_add hg hs]
    change (∫ w : MarkSpace, w.1 ∂(gaussianReal 0 1).prod (marks m)) +
      (∫ w : MarkSpace, markSum b w.2 ∂(gaussianReal 0 1).prod (marks m)) = 0
    rw [integral_fun_fst (fun y => y), integral_fun_snd, integral_id_gaussianReal,mark_sum_centered hp hL]
    simp
  · rw [inward_convolution hp hL, Measure.conv_comm]
    apply infinite_square_convolution
    rw [integrable_map_measure (by fun_prop) hi.aemeasurable]
    exact mark_sum_infinite hp hL

end KacChapterSeven
