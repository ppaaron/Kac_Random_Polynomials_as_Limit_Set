import KacLimitSet2611.GaussianDegreeShift
import KacLimitSet2611.GaussianProductCoordinates
import KacLimitSet2611.GaussianRegression

/-! Cross-degree second moments for the common Gaussian coefficient sample. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

namespace KacLimitSet2611

private theorem measurable_gaussianDegreeProcess_fixed (n : ℤ) (t : ℝ) :
    Measurable (gaussianDegreeProcess n t) :=
  (measurable_gaussianRegularProcess t).comp (measurable_gaussianBackwardCoefficients n)

private theorem memLp_gaussianDegreeProcess_fixed (n : ℤ) (t : ℝ) :
    MemLp (gaussianDegreeProcess n t) 2 gaussianBilateralMeasure :=
  (gaussianRegularProcess_standardLaw t).hasGaussianLaw.memLp_two.comp_measurePreserving
    ⟨measurable_gaussianBackwardCoefficients n,gaussianBackwardCoefficients_map n⟩

private theorem memLp_gaussianBilateral_coordinate (k : ℤ) :
    MemLp (fun ω : ℤ → ℝ => ω k) 2 gaussianBilateralMeasure := by
  have hk : MeasurePreserving (fun ω : ℤ → ℝ => ω k) gaussianBilateralMeasure (gaussianReal 0 1) :=
    ⟨measurable_pi_apply k, Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 1) k⟩
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hk

theorem gaussianDegreeProcess_indep_future_coordinate {n k : ℤ} (h : n < k) (t : ℝ) :
    IndepFun (gaussianDegreeProcess n t) (fun ω : ℤ → ℝ => ω k) gaussianBilateralMeasure := by
  have hd : Disjoint (range (fun j : ℕ => n-(j:ℤ))) (range (fun _ : Unit => k)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨j,rfl⟩ ⟨_,he⟩
    change k = n-(j:ℤ) at he
    omega
  exact (indepFun_gaussianProduct_reindex_of_disjoint _ _ hd).comp
    (measurable_gaussianRegularProcess t) (measurable_pi_apply ())

private theorem integral_gaussianBilateral_coordinate (k : ℤ) :
    (∫ ω : ℤ → ℝ, ω k ∂gaussianBilateralMeasure) = 0 := by
  have h := integral_map (μ := gaussianBilateralMeasure) (measurable_pi_apply k).aemeasurable
    aestronglyMeasurable_id
  rw [show gaussianBilateralMeasure.map (fun ω : ℤ → ℝ => ω k) = gaussianReal 0 1 from
    Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 1) k] at h
  simp only [id_eq, integral_id_gaussianReal] at h
  exact h.symm

private theorem gaussianDegreeProcess_mul_future_integral {n k : ℤ} (h : n < k) (t : ℝ) :
    (∫ ω, gaussianDegreeProcess n t ω*ω k ∂gaussianBilateralMeasure) = 0 := by
  rw [(gaussianDegreeProcess_indep_future_coordinate h t).integral_fun_mul_eq_mul_integral
    (measurable_gaussianDegreeProcess_fixed n t).aestronglyMeasurable
    (measurable_pi_apply k).aestronglyMeasurable, integral_gaussianBilateral_coordinate, mul_zero]

private theorem gaussianDegreeProcess_same_degree_mul_integral (n : ℤ) (u v : ℝ) :
    (∫ ω, gaussianDegreeProcess n u ω*gaussianDegreeProcess n v ω ∂gaussianBilateralMeasure) =
      sechCovariance u v := by
  have hF : Measurable (fun η => gaussianRegularProcess u η*gaussianRegularProcess v η) :=
    (measurable_gaussianRegularProcess u).mul (measurable_gaussianRegularProcess v)
  have h := integral_map (μ := gaussianBilateralMeasure) (measurable_gaussianBackwardCoefficients n).aemeasurable
    hF.aestronglyMeasurable
  rw [gaussianBackwardCoefficients_map] at h
  have hCov := gaussianRegularProcess_covariance u v
  unfold covariance at hCov
  simp only [gaussianRegularProcess_mean, sub_zero] at hCov
  exact h.symm.trans hCov

theorem gaussianDegreeProcess_cross_degree_second_moment (n : ℤ) (h : ℕ) (u v : ℝ) :
    (∫ ω, gaussianDegreeProcess n u ω*gaussianDegreeProcess (n+(h:ℤ)) v ω ∂gaussianBilateralMeasure) =
      (Real.tanh v)^h*sechCovariance u v := by
  let X := gaussianDegreeProcess n u
  let Y := gaussianDegreeProcess n v
  let G (j : ℕ) (ω : ℤ → ℝ) := X ω*ω (n+(h:ℤ)-(j:ℤ))
  let d (j : ℕ) := ((Real.cosh v)⁻¹*(Real.tanh v)^j)
  let t := (Real.tanh v)^h
  have he : (fun ω => X ω*gaussianDegreeProcess (n+(h:ℤ)) v ω) =ᵐ[gaussianBilateralMeasure]
      fun ω => t*(X ω*Y ω)+∑ j ∈ Finset.range h, d j*G j ω := by
    filter_upwards [gaussianDegree_shift_expansion_ae] with ω hω
    rw [hω n h v]
    simp only [X,Y,t,d,G,mul_add,Finset.mul_sum]
    have hsum : (∑ j ∈ Finset.range h, gaussianDegreeProcess n u ω*
        ((Real.cosh v)⁻¹*(ω (n+(h:ℤ)-(j:ℤ)) * (Real.tanh v)^j))) =
      ∑ j ∈ Finset.range h, (Real.cosh v)⁻¹*(Real.tanh v)^j *
        (gaussianDegreeProcess n u ω*ω (n+(h:ℤ)-(j:ℤ))) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    ring
  have hi : Integrable (fun ω => X ω*Y ω) gaussianBilateralMeasure :=
    (memLp_gaussianDegreeProcess_fixed n u).integrable_mul (memLp_gaussianDegreeProcess_fixed n v)
  have hj (j : ℕ) : Integrable (G j) gaussianBilateralMeasure :=
    (memLp_gaussianDegreeProcess_fixed n u).integrable_mul (memLp_gaussianBilateral_coordinate _)
  change (∫ ω, X ω*gaussianDegreeProcess (n+(h:ℤ)) v ω ∂gaussianBilateralMeasure) = _
  rw [integral_congr_ae he, integral_add (hi.const_mul t)
    (integrable_finset_sum _ (fun j _ => (hj j).const_mul (d j))), integral_const_mul,
    integral_finset_sum _ (fun j _ => (hj j).const_mul (d j))]
  have hzero : (∑ j ∈ Finset.range h, ∫ ω, d j *G j ω ∂gaussianBilateralMeasure) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj'
    have hlt := Finset.mem_range.mp hj'
    have hk : n < n+(h:ℤ)-(j:ℤ) := by omega
    rw [integral_const_mul, show (∫ ω, G j ω ∂gaussianBilateralMeasure) = 0 from
      gaussianDegreeProcess_mul_future_integral hk u, mul_zero]
  rw [hzero, add_zero]
  exact congrArg (t * ·) (gaussianDegreeProcess_same_degree_mul_integral n u v)

end KacLimitSet2611
