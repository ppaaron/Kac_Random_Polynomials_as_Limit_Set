import KacChapterSeven.MarkLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

abbrev MarkPath := ℕ → ℝ × ℝ
def marks (m : ℕ → ℝ) : Measure MarkPath := Measure.infinitePi (fun i => markLaw (m i))
def Z (b : ℕ → ℝ) (i : ℕ) (x : MarkPath) : ℝ := marked (b i) (x i)
def V (m b : ℕ → ℝ) (i : ℕ) : ℝ := variance (Z b i) (marks m)

theorem Z_meas (b : ℕ → ℝ) (i : ℕ) : Measurable (Z b i) := by
  unfold Z marked
  fun_prop

theorem base_scale {L : ℝ} {m b : ℕ → ℝ} (hp : InwardParameters L m b) (hL : 0 ≤ L)
    (k : ℕ) : 2 ≤ m (firstLayer k) := by
  induction k with
  | zero =>
    rw [firstLayer,hp.1]
    linarith [Real.add_one_le_exp 4.1]
  | succ k ih =>
    rw [firstLayer,(hp.2 k).2.1,(hp.2 k).1 _ le_rfl]
    refine ih.trans ?_
    exact le_trans (le_mul_of_one_le_right (by linarith : 0 ≤ m (firstLayer k))
      (Real.one_le_exp (by positivity))) (le_mul_of_one_le_right
        (mul_nonneg (by linarith) (Real.exp_pos _).le) (Real.one_le_exp (by positivity)))

theorem all_scales {L : ℝ} {m b : ℕ → ℝ} (hp : InwardParameters L m b) (hL : 0 ≤ L)
    (i : ℕ) : 2 ≤ m i := by
  obtain ⟨hl,hu⟩ := cluster_bounds i
  rw [firstLayer] at hu
  have he := (hp.2 (clusterIndex i)).1 (i-firstLayer (clusterIndex i)) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  rw [he]
  have h := base_scale hp hL (clusterIndex i)
  exact h.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity)))

variable {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
include hm

theorem marks_prob : IsProbabilityMeasure (marks m) := by
  letI := fun i => mark_prob (hm i)
  unfold marks
  infer_instance

theorem marks_eval (i : ℕ) :
    MeasurePreserving (fun x : MarkPath => x i) (marks m) (markLaw (m i)) := by
  letI := fun j => mark_prob (hm j)
  exact measurePreserving_eval_infinitePi (fun i => markLaw (m i)) i

theorem Z_mem (b : ℕ → ℝ) (i : ℕ) : MemLp (Z b i) 2 (marks m) :=
  (marked_mem _ _).comp_measurePreserving (marks_eval hm i)

theorem Z_indep (b : ℕ → ℝ) : iIndepFun (Z b) (marks m) := by
  letI := fun j => mark_prob (hm j)
  exact iIndepFun_infinitePi (P := fun i => markLaw (m i))
    (X := fun i => marked (b i)) (fun _ => by unfold marked; fun_prop)

theorem Z_integral (b : ℕ → ℝ) (i : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (Z b i x) ∂marks m) = ∫ z, f (marked (b i) z) ∂markLaw (m i) := by
  rw [← (marks_eval hm i).map_eq, integral_map (f := fun z => f (marked (b i) z)) (marks_eval hm i).measurable.aemeasurable
    (hf.comp (show Measurable (marked (b i)) by unfold marked; fun_prop)).aestronglyMeasurable]
  rfl

theorem Z_mean (b : ℕ → ℝ) (i : ℕ) : (∫ x, Z b i x ∂marks m) = 3/2 * (b i / m i) :=
  (Z_integral hm b i (fun y => y) measurable_id).trans (marked_mean (hm i) _)

theorem Z_abs (b : ℕ → ℝ) (i : ℕ) : (∫ x, ‖Z b i x‖ ∂marks m) = 3/2 * (|b i| / m i) :=
  (Z_integral hm b i (fun y => ‖y‖) measurable_norm).trans (marked_norm (hm i) _)

theorem Z_square (b : ℕ → ℝ) (i : ℕ) : (∫ x, (Z b i x)^2 ∂marks m) = 7/3 * (b i ^ 2 / m i) :=
  (Z_integral hm b i (fun y => y^2) (by fun_prop)).trans (marked_square (hm i) _)

theorem V_bounds (b : ℕ → ℝ) (i : ℕ) :
    b i ^ 2 / m i ≤ V m b i ∧ V m b i ≤ 3 * (b i ^ 2 / m i) := by
  letI := marks_prob hm
  have h := hm i
  have hpos : 0 < m i := by linarith
  rw [V, variance_eq_sub (Z_mem hm b i)]
  simp only [Pi.pow_apply, Z_square hm, Z_mean hm]
  constructor <;> field_simp <;> nlinarith [sq_nonneg (b i), mul_nonneg (sq_nonneg (b i))
    (show 0 ≤ m i - 2 by linarith)]

theorem prefix_variance (b : ℕ → ℝ) (r : ℕ) :
    (prefixSD m b r)^2 = 1 + ∑ i ∈ Finset.range r, V m b i := by
  letI := marks_prob hm
  let F := ∑ i ∈ Finset.range r, Z b i
  have hF : MemLp F 2 (marks m) := memLp_finset_sum' _ fun i _ => Z_mem hm b i
  have he := variance_add_prod (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)) hF
  rw [variance_id_gaussianReal, NNReal.coe_one,
    show variance F (marks m) = ∑ i ∈ Finset.range r, V m b i from
      IndepFun.variance_sum (fun i _ => Z_mem hm b i)
        (fun _ _ _ _ h => (Z_indep hm b).indepFun h)] at he
  rw [prefixSD, Real.sq_sqrt (variance_nonneg _ _)]
  simpa only [F, Finset.sum_apply, id_eq, Z, marked, markTerm, markSpaceLaw, marks] using he

end KacChapterSeven
