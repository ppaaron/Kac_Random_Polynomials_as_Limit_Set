import KacLimitSet2611.KacSymmetricSignLimits
import KacLimitSet2611.LittlewoodPolynomial
import Mathlib.Probability.Distributions.Uniform

/-! The finite prefix of an iid symmetric sign sequence is uniform
on its Boolean coefficient patterns. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KacLimitSet2611

private noncomputable def realSignBit (x : ℝ) : Bool :=
  if x=1 then true else false

private theorem measurable_realSignBit : Measurable realSignBit := by
  exact measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const

noncomputable def kacSignBits (N : ℕ) (ξ : ℕ → ℝ) : Fin N → Bool :=
  fun j => realSignBit (ξ j.val)

theorem measurable_kacSignBits (N : ℕ) : Measurable (kacSignBits N) :=
  measurable_pi_lambda _ (fun _ => measurable_realSignBit.comp (measurable_pi_apply _))

theorem measurePreserving_kacSignBits {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hp : ν {1}=1/2) (hn : ν {-1}=1/2) (N : ℕ) :
    MeasurePreserving (kacSignBits N) (iidCoefficientMeasure ν)
      (PMF.uniformOfFintype (Fin N → Bool)).toMeasure := by
  let μ := iidCoefficientMeasure ν
  let X (j : Fin N) (ξ : ℕ → ℝ) := realSignBit (ξ j.val)
  have hμ (b : Bool) : ν (realSignBit ⁻¹' {b})=1/2 := by
    cases b
    · have he : (realSignBit ⁻¹' ({false}:Set Bool))=ᵐ[ν] ({-1}:Set ℝ) := by
        apply eventuallyEq_set.mpr
        filter_upwards [(symmetric_sign_ae_signs_and_moments hp hn).1] with x hx
        rcases hx with h | h <;> norm_num [realSignBit,h]
      rw [measure_congr he,hn]
    · have he : realSignBit ⁻¹' ({true}:Set Bool)={1} := by
        ext x
        simp [realSignBit]
      rw [he,hp]
  have hi : iIndepFun X μ :=
    ((iidCoefficient_independent ν).precomp Fin.val_injective).comp (fun _ => realSignBit)
      (fun _ => measurable_realSignBit)
  refine ⟨measurable_kacSignBits N,?_⟩
  apply Measure.ext_of_singleton
  intro u
  have hB : (kacSignBits N ⁻¹' {u})= ⋂ j∈(Finset.univ : Finset (Fin N)), X j ⁻¹' {u j} := by
    ext ξ
    simp only [mem_preimage,mem_singleton_iff,mem_iInter,Finset.mem_univ,true_implies]
    exact funext_iff
  rw [Measure.map_apply (measurable_kacSignBits N) (measurableSet_singleton u),hB,
    hi.measure_inter_preimage_eq_mul Finset.univ (fun _ _ => measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u),PMF.uniformOfFintype_apply]
  have hprod (j : Fin N) : μ (X j ⁻¹' {u j})=1/2 := by
    have hj : MeasurePreserving (fun ξ : ℕ → ℝ => ξ j.val) μ ν :=
      ⟨measurable_pi_apply _,(iidCoefficient_hasLaw ν j.val).map_eq⟩
    change μ ((fun ξ : ℕ → ℝ => ξ j.val) ⁻¹' (realSignBit ⁻¹' {u j}))=_
    rw [hj.measure_preimage ((measurableSet_singleton (u j)).preimage measurable_realSignBit).nullMeasurableSet,
      hμ]
  simp only [hprod,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,one_div]
  rw [ENNReal.inv_pow]

theorem iidKac_measureReal_signBits_event {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hp : ν {1}=1/2) (hn : ν {-1}=1/2) {N : ℕ} (E : Finset (Fin N → Bool)) :
    (iidCoefficientMeasure ν).real (kacSignBits N ⁻¹' (E:Set (Fin N → Bool))) =
      (E.card:ℝ)/(2:ℝ)^N := by
  classical
  rw [measureReal_def,(measurePreserving_kacSignBits hp hn N).measure_preimage E.measurableSet.nullMeasurableSet,
    PMF.toMeasure_uniformOfFintype_apply (E : Set (Fin N → Bool)) E.measurableSet,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]
  simp [ENNReal.toReal_pow]

theorem signPolynomialOfBool_real_eq_kacPolynomial {ξ : ℕ → ℝ} (n : ℕ)
    (hξ : ∀ i, ξ i=1 ∨ ξ i=(-1:ℝ)) :
    signPolynomialOfBool ℝ (kacSignBits (n+1) ξ)=kacPolynomial ξ n := by
  unfold signPolynomialOfBool kacPolynomial
  rw [←Fin.sum_univ_eq_sum_range _ (n+1)]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  rcases hξ i.val with h | h <;> norm_num [kacSignBits,realSignBit,signCoefficient,h]

end KacLimitSet2611
