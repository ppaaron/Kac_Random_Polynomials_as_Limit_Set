import KacChapterSeven.GapPrefix

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem bounded_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hx : MemLp X 2 P) {t : ℝ}
    (ht : ∀ᵐ w ∂P, |t*X w| ≤ 1) :
    Integrable (fun w => Real.exp (t*X w)) P ∧
    mgf X P t ≤ Real.exp (t*(∫ w, X w ∂P)+t^2*(∫ w, X w ^ 2 ∂P)) := by
  have h₁ := (hx.integrable (by norm_num)).const_mul t
  have h₂ := hx.integrable_sq.const_mul (t^2)
  have h₃ := (integrable_const (μ:=P) (1:ℝ)).add h₁
  have hu : ∀ᵐ w ∂P, Real.exp (t*X w) ≤ (1+t*X w)+t^2*X w^2 := by
    filter_upwards [ht] with w hw
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hw)).2
    rw [mul_pow] at h
    linarith only [h]
  have he : Integrable (fun w => Real.exp (t*X w)) P := by
    apply (h₃.add h₂).mono' (Real.continuous_exp.comp_aestronglyMeasurable h₁.aestronglyMeasurable)
    filter_upwards [hu] with w hw
    rwa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine ⟨he,?_⟩
  apply (integral_mono_ae he (h₃.add h₂) hu).trans
  rw [integral_add' h₃ h₂,integral_add' (integrable_const _) h₁,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul]
  apply le_trans _ (Real.add_one_le_exp _)
  exact le_of_eq (by ring)

theorem layer_exp_moment {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (i : ℕ) {t : ℝ}
    (ht : |t| * (2*|b i|) ≤ 1) :
    Integrable (fun w => Real.exp (t*Z b i w)) (marks m) ∧
    mgf (Z b i) (marks m) t ≤ Real.exp (t*(3/2*(b i/m i))+3*t^2*V m b i) := by
  letI := marks_prob hm
  have h : ∀ᵐ w ∂marks m, |t*Z b i w| ≤ 1 := by
    filter_upwards [mark_support hm] with w hw
    obtain ⟨hf,hl,hu⟩ := hw i
    rw [abs_mul]
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases hf with hz | hz
    · simp [Z,marked,hz]
    rw [Z,marked,hz,mul_one,abs_mul,abs_of_nonneg (show 0 ≤ (w i).2 by linarith),mul_comm 2]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  obtain ⟨hi,hu⟩ := bounded_exp_moment (Z_mem hm b i) h
  refine ⟨hi,hu.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [Z_mean hm,Z_square hm]
  apply add_le_add_right
  have h' := (V_bounds hm b i).1
  have h₀ : 0 ≤ b i^2/m i := div_nonneg (sq_nonneg _) (by linarith [hm i])
  rw [mul_comm 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h',h₀]) (sq_nonneg _)

end KacChapterSeven
