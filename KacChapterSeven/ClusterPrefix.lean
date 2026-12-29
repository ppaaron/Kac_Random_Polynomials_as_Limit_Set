import KacChapterSeven.MarkSpacing

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def clusterPrefix (b : Path) (k : ℕ) (w : MarkSpace) :=
  w.1 + ∑ i ∈ Finset.range (firstLayer k), Z b i w.2

def completeMarks (b : Path) (w : MarkSpace) :=
  w.1 + sumLimit (fun j => Z b j w.2)

theorem measurable_completeMarks (b : Path) : Measurable (completeMarks b) :=
  measurable_fst.add (sumLimit_measurable.comp
    (measurable_pi_lambda _ (fun i => (Z_meas b i).comp measurable_snd)))

theorem measurable_clusterPrefix (b : Path) (k : ℕ) : Measurable (clusterPrefix b k) :=
  measurable_fst.add (Finset.measurable_sum _ (fun i _ => (Z_meas b i).comp measurable_snd))

theorem completeMarks_agree (b : Path) (k : ℕ) {w : MarkSpace}
    (h : ∀ i ≥ firstLayer k, (w.2 i).1 = 0) :
    completeMarks b w = clusterPrefix b k w := by
  let f := fun i => Z b i w.2
  have hf (i : ℕ) (hi : i ∉ Finset.range (firstLayer k)) : f i = 0 := by
    simp only [Finset.mem_range,not_lt] at hi
    simp [f,Z,marked,h i hi]
  exact congrArg (w.1 + ·) ((summable_of_ne_finset_zero hf).hasSum.tendsto_sum_nat.limsup_eq.trans
    (tsum_eq_sum hf))

variable {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
include hp hL

set_option maxHeartbeats 1100000 in
theorem completeMarks_law : (markSpaceLaw m).map (completeMarks b) = inwardLaw m b := by
  unfold inwardLaw
  refine Measure.map_congr ?_
  filter_upwards [marks_abs_ae hp hL] with w hw
  have hf : Summable (fun j => Z b j w.2) := by
    apply Summable.of_norm
    exact hw
  exact congrArg (w.1 + ·) hf.hasSum.tendsto_sum_nat.limsup_eq

theorem clusterPrefix_moments (k : ℕ) :
    MemLp (clusterPrefix b k) 2 (markSpaceLaw m) ∧
    (∫ w, clusterPrefix b k w ∂markSpaceLaw m) = 0 ∧
    (∫ w, clusterPrefix b k w ^ 2 ∂markSpaceLaw m) = sd m b k ^ 2 := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  let F := fun x => ∑ i ∈ Finset.range (firstLayer k), Z b i x
  have hf : MemLp F 2 (marks m) := memLp_finset_sum _ fun i _ => Z_mem hm b i
  have hg := (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_fst (ν := marks m))
  have hz := hf.comp_measurePreserving (measurePreserving_snd (μ := gaussianReal 0 1))
  have h2 : MemLp (clusterPrefix b k) 2 (markSpaceLaw m) := hg.add hz
  have hmean : (∫ w, clusterPrefix b k w ∂markSpaceLaw m) = 0 := by
    change (∫ w, w.1 + F w.2 ∂(gaussianReal 0 1).prod (marks m)) = 0
    have hg' : Integrable (fun w : MarkSpace => w.1) ((gaussianReal 0 1).prod (marks m)) :=
      hg.integrable (by norm_num)
    have hz' : Integrable (fun w : MarkSpace => F w.2) ((gaussianReal 0 1).prod (marks m)) :=
      hz.integrable (by norm_num)
    rw [integral_add hg' hz',
        integral_fun_fst (fun x => x),integral_fun_snd,integral_id_gaussianReal,smul_zero,zero_add,probReal_univ,one_smul]
    unfold F
    rw [integral_finset_sum _ (fun i _ => mark_integrable hm i),sum_blocks]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [Z_mean hm, ← Finset.mul_sum,block_balance hp i hm,mul_zero]
  refine ⟨h2,hmean,?_⟩
  rw [sd,prefixSD,Real.sq_sqrt (variance_nonneg _ _)]
  change _ = variance (clusterPrefix b k) (markSpaceLaw m)
  rw [variance_eq_sub h2,hmean,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero]
  rfl

end KacChapterSeven
