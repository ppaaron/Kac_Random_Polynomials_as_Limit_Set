import KacLimitSet2611.FiniteBlockQuadraticCoupling
import KacLimitSet2611.CoupledDifferenceExponentialMoment
import KacLimitSet2611.ExponentialMomentLocalVariance

/-! The coupled block-total error has a local quadratic exponential moment
bound with a variance parameter strictly smaller than linear in block length. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

def finiteBlockTotalError {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ i,(p.1 i-p.2 i)

theorem measurable_finiteBlockTotalError (d : ℕ) :
    Measurable (@finiteBlockTotalError d) := by
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp measurable_fst).sub
    ((measurable_pi_apply i).comp measurable_snd)

theorem exists_iid_gaussian_block_mgf_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ A > (0:ℝ), ∃ a > (0:ℝ), ∀ d > (0:ℕ),
      ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)), IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) ∧
        P.map Prod.snd = standardGaussianFinProduct d ∧
        ∀ t, |t|≤a/Real.sqrt (d:ℝ) →
          Integrable (fun p => Real.exp (t*finiteBlockTotalError p)) P ∧
            mgf finiteBlockTotalError P t ≤ Real.exp (t^2*(A*(d:ℝ)^(1-1/256:ℝ))) := by
  obtain ⟨C,hC,hP⟩ := exists_iid_gaussian_block_quadratic_coupling hExp hmean hsq
  obtain ⟨a,ha,B,hB,h⟩ := exists_uniform_coupled_normalized_error_abs_exp hExp hmean
  let A := (C+(8/a^2)*B)/2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,a/4,by positivity,?_⟩
  intro d hd
  obtain ⟨P,hP₀,hP₁,hP₂,hPVar⟩ := hP d hd
  letI : IsProbabilityMeasure P := hP₀
  refine ⟨P,hP₀,hP₁,hP₂,?_⟩
  let s := Real.sqrt (d:ℝ)
  let T : (Fin d → ℝ) → ℝ := normalizedFiniteBlockSum
  let U (p : (Fin d → ℝ) × (Fin d → ℝ)) := T p.1-T p.2
  let ρ := P.map U
  let q := (d:ℝ)^(-1/256:ℝ)
  have hm : Measurable U := ((measurable_normalizedFiniteBlockSum d).comp measurable_fst).sub
    ((measurable_normalizedFiniteBlockSum d).comp measurable_snd)
  letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hs : 0 < s := Real.sqrt_pos.mpr hD
  have hss : s^2=(d:ℝ) := Real.sq_sqrt hD.le
  have hq : 0 < q := Real.rpow_pos_of_pos hD _
  obtain ⟨hI,hBnd,hZero⟩ := h d hd P hP₁ hP₂
  have hφ : Measurable (fun x : ℝ => Real.exp (a*|x|)) := by fun_prop
  have hPexp : Integrable (fun x : ℝ => Real.exp (a*|x|)) ρ :=
    (integrable_map_measure hφ.aestronglyMeasurable hm.aemeasurable).mpr hI
  have hPexpB : (∫ x, Real.exp (a*|x|) ∂ρ) ≤ B :=
    (integral_map hm.aemeasurable hφ.aestronglyMeasurable).trans_le hBnd
  have h0 : (∫ x : ℝ,x ∂ρ)=0 :=
    (integral_map (f:=id) hm.aemeasurable measurable_id.aestronglyMeasurable).trans hZero
  have hvar : (∫ x : ℝ,x^2 ∂ρ) ≤ C*q^2 := by
    have he : q^2=(d:ℝ)^(-1/128:ℝ) := by
      simpa only [q,← Real.rpow_natCast,← Real.rpow_mul hD.le] using
        (show (d:ℝ)^((-1/256:ℝ)*(2:ℕ)) = (d:ℝ)^(-1/128:ℝ) by norm_num)
    have hMap := integral_map (μ:=P) (f:=fun x : ℝ => x^2) hm.aemeasurable
      (by fun_prop)
    rw [he,hMap]
    exact hPVar
  have hE (p : (Fin d → ℝ) × (Fin d → ℝ)) : finiteBlockTotalError p = s * U p := by
    unfold finiteBlockTotalError U T normalizedFiniteBlockSum
    rw [Finset.sum_sub_distrib,←sub_div]
    exact (mul_div_cancel₀ _ hs.ne').symm
  intro t ht
  have ht' : |t*s|≤a/4 := by
    rw [abs_mul,abs_of_pos hs]
    exact (le_div_iff₀ hs).mp ht
  obtain ⟨htI,htB⟩ := local_exp_moment_bound_of_small_second ha hq hPexp hPexpB h0 hvar ht'
  have hat : Measurable (fun z : ℝ => Real.exp ((t*s)*z)) := by fun_prop
  have hQInt : Integrable ((fun z : ℝ => Real.exp ((t*s)*z)) ∘ U) P :=
    (integrable_map_measure hat.aestronglyMeasurable hm.aemeasurable).mp htI
  refine ⟨by simpa only [Function.comp_apply,hE,mul_assoc] using hQInt,?_⟩
  have hMap := integral_map (μ:=P) hm.aemeasurable hat.aestronglyMeasurable
  change (∫ z,Real.exp ((t*s)*z) ∂ρ) = ∫ p,Real.exp ((t*s)*U p) ∂P at hMap
  unfold mgf
  simp_rw [hE,←mul_assoc]
  rw [←hMap]
  refine htB.trans_eq ?_
  have hqD : (d:ℝ)*q = (d:ℝ)^(1-1/256:ℝ) := by
    calc
      _ = (d:ℝ)^(1:ℝ)*(d:ℝ)^(-1/256:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hD]; congr 1; ring
  change Real.exp (A*q*(t*s)^2) = _
  rw [mul_pow,hss,←hqD]
  congr 1
  ring

end KacLimitSet2611

