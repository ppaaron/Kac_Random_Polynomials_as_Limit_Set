import KacChapterSeven.MarkImprovement

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def evalLaw (ν : Measure ℝ) (w : Path) (N : ℕ) :=
  (iidCoefficientMeasure ν).map (fun x => ∑ i ∈ Finset.range N, w i*x i)

theorem evalLaw_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] (w : Path) (N : ℕ) :
    IsProbabilityMeasure (evalLaw ν w N) :=
  Measure.isProbabilityMeasure_map (Measurable.aemeasurable (by fun_prop))

theorem evalLaw_step {ν : Measure ℝ} [IsProbabilityMeasure ν] (w : Path) (N : ℕ) :
    evalLaw ν w (N+1) = Measure.conv (evalLaw ν w N) (ν.map (fun t => w N*t)) := by
  let F (j : ℕ) (x : Path) := w j * x j
  have hm (j : ℕ) : Measurable (F j) := measurable_const.mul (measurable_pi_apply _)
  have hI : iIndepFun F (iidCoefficientMeasure ν) :=
    (iidCoefficient_independent ν).comp (fun j y => w j*y) (fun j => by fun_prop)
  let G (x : Path) := ∑ j ∈ Finset.range N, w j*x j
  have hg : Measurable G := by unfold G; fun_prop
  have hj : IndepFun G (F N) (iidCoefficientMeasure ν) := by
    have h := hI.indepFun_finset_sum_of_notMem hm (s := Finset.range N) (i := N) (by simp)
    rwa [show (∑ j ∈ Finset.range N, F j) = G by ext x; exact Finset.sum_apply x _ _] at h
  have he : (iidCoefficientMeasure ν).map (F N) = ν.map (fun t => w N*t) := by
    have h := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) N
    calc
      _ = ((iidCoefficientMeasure ν).map (Function.eval N)).map (fun t => w N*t) := by
        rw [Measure.map_map (by fun_prop) h.measurable]
        rfl
      _ = _ := by rw [iidCoefficientMeasure,h.map_eq]
  rw [evalLaw,show (fun x : Path => ∑ i ∈ Finset.range (N+1), w i*x i) = G + F N by
    ext x; exact Finset.sum_range_succ _ _,hj.map_add_eq_map_conv_map hg (hm N),he]
  rfl

theorem evalLaw_mass {L : ℝ} {m b : Path} (h : InwardParameters L m b) (hL : 30 ≤ L)
    (k : ℕ) (w : Path) {r p : ℝ} (hp : 0 ≤ p) {M N : ℕ} (hMN : M ≤ N)
    (ha : ∀ i < M, 0 < |w i*b k| ∧ 2*r ≤ |w i*b k| * p) :
    ShortMass (evalLaw (inwardLaw m b) w N) r (p + (1-1/m k)^M) := by
  let ν := inwardLaw m b
  letI : IsProbabilityMeasure ν := (inward_heavy h hL).1
  have hv : 0 ≤ 1 - 1/m k := by
    have hh := all_scales h (by linarith) k
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < m k)).mpr (by linarith))
  have H (i : ℕ) (hi : i ≤ M) : ShortMass (evalLaw ν w i) r (p + (1-1/m k)^i) := by
    induction i with
    | zero =>
      letI := evalLaw_prob (ν := ν) w 0
      intro z
      exact prob_le_one.trans (by rw [pow_zero]; exact ENNReal.one_le_ofReal.mpr (by linarith))
    | succ i ih =>
      letI := evalLaw_prob (ν := ν) w i
      rw [evalLaw_step,pow_succ',show ν = inwardLaw m b by rfl]
      exact mark_convolution_step h hL k hp (pow_nonneg hv i) (ih (by omega))
        (ha i hi).1 (ha i hi).2
  induction N, hMN using Nat.le_induction with
  | base => exact H M le_rfl
  | succ N _ ih =>
    letI := evalLaw_prob (ν := ν) w N
    letI := Measure.isProbabilityMeasure_map (μ := ν) (f := fun t : ℝ => w N*t) (by fun_prop)
    rw [evalLaw_step]
    exact short_conv ih _

end KacChapterSeven
