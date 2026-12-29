import KacLimitSet2611.KacLimitIntervalTheorem

/-! The sign-law specialization of Theorem 1.2 for distinct real roots. -/
open MeasureTheory ProbabilityTheory Filter Set

namespace KacLimitSet2611

theorem symmetric_sign_ae_signs_and_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    (∀ᵐ x ∂ν, x=1 ∨ x=-1) ∧ HasAbsoluteExponentialMoment ν ∧
      (∫ x : ℝ,x ∂ν)=0 ∧ (∫ x : ℝ,x^2 ∂ν)=1 := by
  let A : Set ℝ := {1}
  let B : Set ℝ := {-1}
  have hA : MeasurableSet A := measurableSet_singleton _
  have hB : MeasurableSet B := measurableSet_singleton _
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h₁ : x=(1:ℝ) := hx
    have h₂ : x=(-1:ℝ) := hy
    linarith only [h₁,h₂]
  have hFull : ∀ᵐ x ∂ν, x=1 ∨ x=-1 := by
    apply (mem_ae_iff_prob_eq_one (hA.union hB)).mpr
    rw [measure_union hAB hB,hp,hn,one_div,ENNReal.inv_two_add_inv_two]
  have hAbs : ∀ᵐ x ∂ν, |x|=1 := by
    filter_upwards [hFull] with x hx
    rcases hx with h | h <;> norm_num [h]
  refine ⟨hFull,⟨1,zero_lt_one,?_⟩,?_,?_⟩
  · apply (integrable_const (Real.exp 1)).congr
    filter_upwards [hAbs] with x hx
    simp only [one_mul,hx]
  · have hform : (fun x : ℝ => x) =ᵐ[ν] fun x => 2*A.indicator (fun _ => (1:ℝ)) x-1 := by
      filter_upwards [hFull] with x hx
      rcases hx with h | h <;> norm_num [h,A,Set.indicator_apply]
    have hI : Integrable (A.indicator (fun _ : ℝ => (1:ℝ))) ν :=
      (integrable_const _).indicator hA
    rw [integral_congr_ae hform,integral_sub (hI.const_mul 2) (integrable_const 1),
      integral_const_mul,integral_indicator_const 1 hA]
    have hAreal : ν.real A=1/2 := by
      change (ν {1}).toReal=_
      rw [hp]
      norm_num
    simp [hAreal]
  · have heq : (fun x : ℝ => x^2)=ᵐ[ν] fun _ => (1:ℝ) := by
      filter_upwards [hFull] with x hx
      rcases hx with h | h <;> norm_num [h]
    rw [integral_congr_ae heq]
    simp

theorem iidKac_symmetric_sign_limit_intervals
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi)
        (1/Real.pi+kacCriticalLevel) ∧
      HasKacLimitInterval (normalizedRootCount ξ {x | 1 < |x|}) 0 kacCriticalLevel := by
  obtain ⟨_,hExp,hme,hsq⟩ := symmetric_sign_ae_signs_and_moments hp hn
  exact iidKac_theorem_one_two hExp hme hsq

end KacLimitSet2611
