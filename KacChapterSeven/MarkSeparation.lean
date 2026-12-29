import KacChapterSeven.OscillationReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def maskedMark (k : ℕ) (b : Path) (i : ℕ) (x : MarkPath) := if i = k then 0 else Z b i x

theorem maskedMark_indep {m : Path} (hm : ∀ i, 2 ≤ m i) (k : ℕ) (b : Path) :
    IndepFun (Z b k) (fun x i => maskedMark k b i x) (marks m) := by
  letI := marks_prob hm
  apply IndepFun.indepFun_process (Z_meas _ _) (Y := maskedMark k b)
  · intro i
    unfold maskedMark
    by_cases h : i = k
    · simp only [h,ite_true]; exact measurable_const
    · simp only [h,ite_false]; exact Z_meas b i
  intro I
  let S : Finset ℕ := {k}
  let T := I.erase k
  let f (x : S → ℝ) := x ⟨k,by simp [S]⟩
  let g (x : T → ℝ) (i : I) := if h : i.val = k then 0 else x ⟨i.val,Finset.mem_erase.mpr ⟨h,i.property⟩⟩
  have hf : Measurable f := measurable_pi_apply _
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i.val = k
    · simp only [g,dif_pos h]; exact measurable_const
    · simp only [g,dif_neg h]; exact measurable_pi_apply _
  have he : (fun x (i : I) => maskedMark k b i.val x) =
      g ∘ (fun x (j : T) => Z b j.val x) := by
    ext x i
    by_cases h : i.val = k <;> simp [g,maskedMark,h]
  rw [he]
  exact ((Z_indep hm b).indepFun_finset S T (by simp [S,T]) (Z_meas b)).comp hf hg

def sumLimit (x : Path) := limsup (fun n => ∑ j ∈ Finset.range n, x j) atTop

theorem sumLimit_measurable : Measurable sumLimit :=
  Measurable.limsup (fun n => Finset.measurable_sum (Finset.range n) fun i _ => measurable_pi_apply i)

theorem split_mark_convolution {L : ℝ} {m b : Path} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (k : ℕ) : ∃ R : Measure ℝ, IsProbabilityMeasure R ∧
      inwardLaw m b = Measure.conv R ((markLaw (m k)).map (marked (b k))) := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  let Y := fun x i => maskedMark k b i x
  have hy : Measurable Y := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i = k
    · simp only [Y,maskedMark,h,ite_true]; exact measurable_const
    · simp only [Y,maskedMark,h,ite_false]; exact Z_meas b i
  let W := sumLimit ∘ Y
  have hw : Measurable W := sumLimit_measurable.comp hy
  have hh : IndepFun W (Z b k) (marks m) :=
    ((maskedMark_indep hm k b).comp measurable_id sumLimit_measurable).symm
  have he : markSum b =ᵐ[marks m] W + Z b k := by
    filter_upwards [ae_series_abs (Z_meas b) (mark_integrable hm) (marks_norm_summable hp hL)] with x hx
    have hs := hx.of_norm
    have hz : Summable (Y x) := by
      apply Summable.of_norm_bounded hx
      intro i
      by_cases h : i = k <;> simp [Y,maskedMark,h]
    have ht : W x = ∑' i, Y x i := hz.hasSum.tendsto_sum_nat.limsup_eq
    rw [Pi.add_apply,ht,add_comm,markSum,hs.tsum_eq_add_tsum_ite k]
    rfl
  letI := Measure.isProbabilityMeasure_map (μ := marks m) hw.aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ := marks m) (Z_meas b k).aemeasurable
  have hZ : (marks m).map (Z b k) = (markLaw (m k)).map (marked (b k)) := by
    rw [← (marks_eval hm k).map_eq, Measure.map_map (by unfold marked; fun_prop) (marks_eval hm k).measurable]
    rfl
  refine ⟨Measure.conv (gaussianReal 0 1) ((marks m).map W), inferInstance, ?_⟩
  rw [inward_convolution hp hL,Measure.map_congr he,hh.map_add_eq_map_conv_map hw (Z_meas b k),
    ← hZ,Measure.conv_assoc]

end KacChapterSeven
