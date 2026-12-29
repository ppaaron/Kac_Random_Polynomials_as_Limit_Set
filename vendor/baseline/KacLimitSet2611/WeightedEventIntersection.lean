import Mathlib

/-! The weighted probability bound for intersections. The unused weight
is assigned to the constant event of probability one. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_iInter_le_weighted_prod
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (hE : ∀ i,MeasurableSet (E i))
    (w : ι → ℝ) (hw : ∀ i,0≤w i) (hs : (∑ i,w i)≤1) :
    μ.real (⋂ i,E i) ≤ ∏ i,(μ.real (E i))^(w i) := by
  classical
  let p (i : ι) := μ.real (E i)
  have hp₀ (i : ι) : 0 ≤ p i := measureReal_nonneg
  have hprod₀ : 0 ≤ ∏ i,(p i)^(w i) :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hp₀ i) _)
  by_cases hz : ∃ i,p i=0
  · obtain ⟨i,hi⟩ := hz
    change μ.real (⋂ i,E i) ≤ ∏ i,(p i)^(w i)
    calc
      _ ≤ p i := measureReal_mono (iInter_subset E i)
      _ = 0 := hi
      _ ≤ _ := hprod₀
  have hp (i : ι) : 0 < p i :=
    lt_of_le_of_ne (hp₀ i) (fun h => hz ⟨i,h.symm⟩)
  let A := ⋂ i,E i
  let D := ∏ i,(p i)^(w i)
  let c := 1-∑ i,w i
  let v (i : Option ι) := i.elim c w
  let f (i : ι) : Ω → ℝ := (E i).indicator (fun _ => (p i)⁻¹)
  have hA : MeasurableSet A := MeasurableSet.iInter hE
  have hD : 0 < D := Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hp i) _)
  have hc : 0 ≤ c := sub_nonneg.mpr hs
  have hv (i : Option ι) : 0 ≤ v i := by cases i <;> first | exact hc | exact hw _
  have hvSum : ∑ i,v i=1 := by
    rw [Fintype.sum_option]
    change c+(∑ i,w i)=1
    exact sub_add_cancel _ _
  have hfInt (i : ι) : Integrable (f i) μ :=
    (integrable_const _).indicator (hE i)
  have hfNon (i : ι) (x : Ω) : 0≤f i x :=
    Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (hp₀ i)) x
  have hfMean (i : ι) : ∫ x,f i x ∂μ = 1 := by
    simp only [f,integral_indicator (hE i),integral_const,smul_eq_mul,
      measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter]
    change p i*(p i)⁻¹=1
    exact mul_inv_cancel₀ (hp i).ne'
  have hpt (x : Ω) : A.indicator (fun _ => D⁻¹) x ≤ c+∑ i,w i*f i x := by
    by_cases hx : x∈A
    · have hxi : ∀ i,x∈E i := Set.mem_iInter.mp hx
      let z (i : Option ι) := i.elim 1 (fun i => f i x)
      have hz (i : Option ι) : 0 ≤ z i := by cases i <;> first | exact zero_le_one | exact hfNon _ _
      have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Option ι))
        v z (fun i _ => hv i) hvSum (fun i _ => hz i)
      change (∏ i,z i^(v i)) ≤ ∑ i,v i*z i at h
      rw [Fintype.prod_option,Fintype.sum_option] at h
      change (1:ℝ)^c*(∏ i,(f i x)^(w i)) ≤ c*1+∑ i,w i*f i x at h
      have he (i : ι) : (f i x)^(w i)=((p i)^(w i))⁻¹ := by
        change ((E i).indicator (fun _ => (p i)⁻¹) x)^(w i)=((p i)^(w i))⁻¹
        rw [Set.indicator_of_mem (hxi i),Real.inv_rpow (hp₀ i)]
      simp only [he,one_mul,mul_one,Real.one_rpow,Finset.prod_inv_distrib] at h
      rw [Set.indicator_of_mem hx]
      exact h
    · rw [Set.indicator_of_notMem hx]
      exact add_nonneg hc (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hfNon i x)))
  have hL : Integrable (A.indicator (fun _ => D⁻¹)) μ :=
    (integrable_const _).indicator hA
  have hR i (_ : i∈(Finset.univ : Finset ι)) : Integrable (fun x => w i*f i x) μ :=
    (hfInt i).const_mul _
  have h := integral_mono hL ((integrable_const c).add (integrable_finset_sum _ hR)) hpt
  change (∫ x,A.indicator (fun _ => D⁻¹) x ∂μ) ≤ (∫ x,c+∑ i,w i*f i x ∂μ) at h
  rw [integral_indicator hA,integral_const,integral_add (integrable_const c)
    (integrable_finset_sum _ hR),integral_finset_sum _ hR,integral_const] at h
  simp only [integral_const_mul,hfMean,mul_one,probReal_univ,smul_eq_mul,one_mul,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  have hc' : c+(∑ i,w i)=1 := sub_add_cancel _ _
  rw [hc'] at h
  change μ.real A/D≤1 at h
  exact (div_le_one hD).mp h

end KacLimitSet2611

