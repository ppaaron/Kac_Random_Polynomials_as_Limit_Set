import KacChapterSeven.GapSize

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem gapLaw_moments {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (k : ℕ) :
    (∫ x, x ∂gapLaw m b k) = 0 ∧ (∫ x, x ^ 2 ∂gapLaw m b k) = 1 ∧
      Integrable (fun x => |x|^3) (gapLaw m b k) ∧
      third (gapLaw m b k) ≤ 2*gapHeight L k + 8*third (gaussianReal 0 1) := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  let X := gapVar m b k
  have hx : Measurable X := gapVar_meas _ _ _
  have hd : 0 < sd m b (k+1) := zero_lt_one.trans_le (sd_large hm b _)
  obtain ⟨_,hμ,hv⟩ := clusterPrefix_moments hp hL (k+1)
  have hs : (∫ w, X w ^ 2 ∂markSpaceLaw m) = 1 := by
    simp_rw [X,gapVar,div_pow]
    rw [integral_div,hv,div_self (by positivity)]
  have hg : MeasurePreserving Prod.fst (markSpaceLaw m) (gaussianReal 0 1) :=
    measurePreserving_fst (ν := marks m)
  have ht : (∫ w, |w.1|^3 ∂markSpaceLaw m) = third (gaussianReal 0 1) :=
    hg.hasLaw.integral_comp (f := fun x : ℝ => |x|^3) (by fun_prop)
  have i₁ := (memLp_two_of_second_moment_one hx hs).integrable_sq.const_mul (2*gapHeight L k)
  have i₂ : Integrable (fun w : MarkSpace => 8*|w.1|^3) (markSpaceLaw m) :=
    (hg.integrable_comp_of_integrable gaussian_third).const_mul _
  have hb : ∀ᵐ w ∂markSpaceLaw m,
      |X w|^3 ≤ 2*gapHeight L k * X w ^ 2 + 8*|w.1|^3 :=
    (gapVar_size hp hL k).mono fun w hw => cube_of_split (gapHeight_pos _ _).le hw
  have hi : Integrable (fun w => |X w|^3) (markSpaceLaw m) := by
    refine (i₁.add i₂).mono' (by fun_prop) ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact hw
  unfold gapLaw third
  refine ⟨?_,?_,?_,?_⟩
  · rw [integral_map hx.aemeasurable (by fun_prop)]
    simp only [X,gapVar,integral_div,hμ,zero_div]
  · rw [integral_map hx.aemeasurable (by fun_prop)]
    exact hs
  · exact (integrable_map_measure (by fun_prop) hx.aemeasurable).mpr hi
  · rw [integral_map hx.aemeasurable (by fun_prop)]
    refine (integral_mono_ae hi (i₁.add i₂) hb).trans_eq ?_
    erw [integral_add i₁ i₂]
    erw [integral_const_mul,integral_const_mul,hs,ht,mul_one]
    rfl

end KacChapterSeven
