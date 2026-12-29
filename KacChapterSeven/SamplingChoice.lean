import KacChapterSeven.ShallowNoise

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem sampling_choice {m b : Path} {L T t h γ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hT : 3 ≤ T) (ht : 0 < t) (hx : Real.log T ≤ t⁻¹)
    (hγ : 0 < γ) (hh : 2*jetFloor L γ T ≤ h) :
    ∃ (X : ℕ → MarkTable → ℝ) (r p : ℝ), iIndepFun X (tableLaw m) ∧
      (∀ j, Measurable (X j)) ∧ 0 < r ∧ 0 < p ∧ p ≤ 1 ∧ t/p ≤ 1/T^6+2/Real.log T ∧
      1 ≤ 8*(r*√p)*Real.exp (γ*h/4) ∧
      (∀ i z, ((tableLaw m).map (X i)).real (Icc (z-r) (z+r)) ≤ 1-p) ∧
      ∀ i : ℕ, t⁻¹/T^6 ≤ (i:ℝ)+1 → ∀ w, X i w = localCoeff m b i (w i)/scaleSD m b t⁻¹ := by
  have hm := all_scales hp (by linarith)
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  rcases le_total (T^12) t⁻¹ with hu | hu
  · obtain ⟨hb,hr,hp',hp₁,htp⟩ := fresh_conditions hp hL ht hT hu
    have hj : jetFloor L γ T ≤ h := by
      have : 0 ≤ jetFloor L γ T := by unfold jetFloor; positivity
      linarith
    exact ⟨_,_,_,freshSample_independent hm b T t⁻¹,freshSample_meas _ _ _ _,hr,hp',hp₁,
      htp.trans (le_add_of_nonneg_right (by positivity)),fresh_loss_limit hp hL hγ hT hu hj,
      freshSample_noise hm T _ hb,fun _ hi => freshSample_local hp hL hT hu hi⟩
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  let S := scaleSD m b t⁻¹
  have hs : 0 < S := scaleSD_pos hm _ _
  let f (i : ℕ) (z : MarkSpace) := localCoeff m b i z/S
  have hf (i : ℕ) : Measurable (f i) := (truncatedCoeff_meas _ _).div_const _
  refine ⟨fun i w => f i (w i), (1/4)/S, 1/2,
    iIndepFun_infinitePi (P:=fun _ => markSpaceLaw m) hf,
    fun i => (hf i).comp (measurable_pi_apply _), by positivity, by norm_num, by norm_num,?_,?_,?_,
    fun _ _ _ => rfl⟩
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [inv_eq_one_div,le_div_iff₀ ht] at hx
    rw [le_div_iff₀ (zero_lt_one.trans_le hl)]
    linarith only [hx]
  · have h₁ : 1/2 ≤ √((1:ℝ)/2) := Real.le_sqrt_of_sq_le (by norm_num)
    have h₂ := shallow_scale hp hL hT (hl.trans hx) hu hγ hh
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (1/4)/S by positivity)) (by norm_num : (0:ℝ) ≤ 8))
      h₂ hs.le (by positivity))
    change 1 ≤ 8*((1/4)/S*(1/2))*S
    field_simp
    norm_num
  · intro i
    have hn := (gaussian_base_noise hm b (localCut m i)).div hs
    have hi := hn.transfer (hf i)
      (measurePreserving_eval_infinitePi (fun _ : ℕ => markSpaceLaw m) i)
    exact hi.real ((hf i).comp (measurable_pi_apply i)) (by norm_num)

end KacChapterSeven
