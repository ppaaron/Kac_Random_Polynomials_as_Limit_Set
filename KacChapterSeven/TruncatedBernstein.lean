import KacChapterSeven.LayerBernstein

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def truncatedCoeff (b : Path) (r : ℕ) (w : MarkSpace) :=
  w.1 + ∑ i ∈ Finset.range r, Z b i w.2

def truncatedMean (m b : Path) (r : ℕ) :=
  3/2 * ∑ i ∈ Finset.range r, b i / m i

theorem truncatedCoeff_meas (b : Path) (r : ℕ) : Measurable (truncatedCoeff b r) :=
  measurable_fst.add (Finset.measurable_sum _ (fun i _ => (Z_meas b i).comp measurable_snd))

theorem truncatedMean_zero {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hm : ∀ i, 2 ≤ m i) (k : ℕ) : truncatedMean m b (firstLayer k) = 0 := by
  unfold truncatedMean
  rw [sum_blocks,Finset.sum_eq_zero (fun i _ => block_balance hp i hm),mul_zero]

theorem truncated_exp_moment {m b : Path} (hm : ∀ i, 2 ≤ m i) (r : ℕ) {t : ℝ}
    (ht : ∀ i < r, |t| * (2*|b i|) ≤ 1) :
    Integrable (fun w => Real.exp (t*truncatedCoeff b r w)) (markSpaceLaw m) ∧
    mgf (truncatedCoeff b r) (markSpaceLaw m) t ≤
      Real.exp (t*truncatedMean m b r + 3*t^2*prefixSD m b r^2) := by
  letI := marks_prob hm
  let F := ∑ i ∈ Finset.range r, Z b i
  have hF : Measurable F := by
    simpa only [F,Finset.sum_apply,show (∑ i ∈ Finset.range r, Z b i) =
        (fun z => ∑ i ∈ Finset.range r, Z b i z) from funext (fun z => Finset.sum_apply z _ _)] using
      Finset.measurable_sum (Finset.range r) (fun i _ => Z_meas b i)
  let X : MarkSpace → ℝ := Prod.fst
  let Y : MarkSpace → ℝ := F ∘ Prod.snd
  have he : truncatedCoeff b r = X+Y := by
    ext w
    simp [truncatedCoeff,X,Y,F,Finset.sum_apply]
  have hig : MeasurePreserving X (markSpaceLaw m) (gaussianReal 0 1) :=
    measurePreserving_fst (ν:=marks m)
  have his : MeasurePreserving Prod.snd (markSpaceLaw m) (marks m) :=
    measurePreserving_snd (μ:=gaussianReal 0 1) (ν:=marks m)
  have hX : Integrable (fun w => Real.exp (t*X w)) (markSpaceLaw m) :=
    hig.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal t)
  have hI (i : ℕ) (hi : i ∈ Finset.range r) :=
    layer_exp_moment hm b i (ht i (Finset.mem_range.mp hi))
  have hF' : Integrable (fun w => Real.exp (t*F w)) (marks m) :=
    (Z_indep hm b).integrable_exp_mul_sum (Z_meas b) (fun i hi => (hI i hi).1)
  have hY : Integrable (fun w => Real.exp (t*Y w)) (markSpaceLaw m) :=
    his.integrable_comp_of_integrable hF'
  have hi : IndepFun X Y (markSpaceLaw m) := indepFun_prod (μ:=gaussianReal 0 1) (ν:=marks m) measurable_id hF
  rw [he]
  refine ⟨hi.integrable_exp_mul_add hX hY,?_⟩
  have hmY : mgf Y (markSpaceLaw m) t = mgf F (marks m) t := by
    exact (integral_fun_snd (μ:=gaussianReal 0 1) (ν:=marks m)
      (fun z => Real.exp (t * F z))).trans (by rw [probReal_univ,one_smul]; rfl)
  rw [hi.mgf_add hX.aestronglyMeasurable hY.aestronglyMeasurable,mgf_gaussianReal hig.map_eq,
    hmY,(Z_indep hm b).mgf_sum (Z_meas b)]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i hi => (mgf_pos (hI i hi).1).le) (fun i hi => (hI i hi).2)) (Real.exp_pos _).le)
  rw [←Real.exp_sum,←Real.exp_add,Real.exp_le_exp,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,NNReal.coe_one,prefix_variance hm,
    truncatedMean]
  linarith only [sq_nonneg t]

end KacChapterSeven
