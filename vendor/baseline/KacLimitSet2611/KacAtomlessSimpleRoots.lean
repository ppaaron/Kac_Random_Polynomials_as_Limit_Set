import KacLimitSet2611.AtomlessConstantTerm
import KacLimitSet2611.IidCoefficientSplit
import KacLimitSet2611.RealRootMultiplicity

/-! Full degree and simple complex roots for atomless iid coefficients,
using the independence of the constant term from the other coefficients. -/
open Filter MeasureTheory ProbabilityTheory Polynomial Set Finset

namespace KacLimitSet2611

private theorem measurePreserving_iid_tail_and_head (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun ξ : ℕ → ℝ => ((fun j => ξ (j+1)), ξ 0))
      (iidCoefficientMeasure ν) ((iidCoefficientMeasure ν).prod ν) := by
  let μ := iidCoefficientMeasure ν
  let F (ξ : ℕ → ℝ) := reindexCoefficients Nat.succ ξ
  let G (ξ : ℕ → ℝ) := ξ 0
  have hF : MeasurePreserving F μ μ := by
    exact measurePreserving_iidCoefficientReindex ν Nat.succ Nat.succ_injective
  have hG : MeasurePreserving G μ ν := ⟨measurable_pi_apply 0,(iidCoefficient_hasLaw ν 0).map_eq⟩
  let M (j : ℕ) : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.comap (fun ξ => ξ j) inferInstance
  have hM (j : ℕ) : M j ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) := measurable_iff_comap_le.mp (measurable_pi_apply j)
  have hd : Disjoint (Set.range Nat.succ) ({0}:Set ℕ) := by
    rw [Set.disjoint_right]
    rintro _ (rfl : _ = 0) ⟨j,hj⟩
    omega
  have hi := indep_iSup_of_disjoint hM (iidCoefficient_independent ν).iIndep hd
  have hf : MeasurableSpace.comap F inferInstance ≤ ⨆ j ∈ Set.range Nat.succ, M j := by
    simp only [F,MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,
      Function.comp_def,reindexCoefficients]
    exact iSup_le (fun j => le_iSup_of_le j.succ (le_iSup_of_le (mem_range_self j) le_rfl))
  have hg : MeasurableSpace.comap G inferInstance ≤ ⨆ j ∈ ({0}:Set ℕ), M j :=
    le_iSup_of_le 0 (le_iSup_of_le (by simp) le_rfl)
  have hFG : IndepFun F G μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi hf) hg
  have h := (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp hFG
  rw [hF.map_eq,hG.map_eq] at h
  exact ⟨hF.measurable.prodMk hG.measurable,h⟩

private noncomputable def kacTailComplexPolynomial (n : ℕ) (ξ : ℕ → ℝ) : ℂ[X] :=
  X*(kacPolynomial ξ n).map Complex.ofRealHom

private theorem kacTailComplexPolynomial_derivative_ne_zero {n : ℕ} {ξ : ℕ → ℝ}
    (h : ξ n≠0) : (kacTailComplexPolynomial n ξ).derivative≠0 := by
  intro hz
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff n) hz
  simp only [kacTailComplexPolynomial,coeff_derivative,coeff_X_mul,coeff_map,
    kacPolynomial_coeff ξ (show n≤n from le_rfl),Complex.ofRealHom_eq_coe,coeff_zero] at hcoeff
  have hn : ((n+1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.cast_add,Nat.cast_one] at hn
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr h) hn) hcoeff

private theorem measurable_kacTailComplexPolynomial_eval (n : ℕ) (z : ℂ) :
    Measurable (fun ξ => (kacTailComplexPolynomial n ξ).eval z) := by
  simp only [kacTailComplexPolynomial,kacPolynomial,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_X,eval_finset_sum,
    eval_C,eval_pow]
  exact measurable_const.mul (Finset.measurable_sum _ (fun j _ =>
    (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)).mul_const _))

private theorem measurable_kacTailComplexPolynomial_derivative_eval (n : ℕ) (z : ℂ) :
    Measurable (fun ξ => (kacTailComplexPolynomial n ξ).derivative.eval z) := by
  let F (ξ : ℕ → ℝ) := (kacPolynomial ξ n).map Complex.ofRealHom
  have hm (j : ℕ) : Measurable (fun ξ : ℕ → ℝ => (ξ j:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)
  have h₁ : Measurable (fun ξ => (F ξ).eval z) := by
    simp only [F,kacPolynomial,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,
      Complex.ofRealHom_eq_coe]
    exact Finset.measurable_sum _ (fun j _ => (hm j).mul_const _)
  have h₂ : Measurable (fun ξ => (F ξ).derivative.eval z) := by
    simp only [F,kacPolynomial,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,derivative_sum,derivative_mul,derivative_C,
      zero_mul,zero_add,derivative_X_pow,eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,
      Complex.ofRealHom_eq_coe]
    exact Finset.measurable_sum _ (fun j _ => (hm j).mul_const _)
  simpa only [kacTailComplexPolynomial,derivative_mul,derivative_X,one_mul,
    eval_add,eval_mul,eval_X,F] using h₁.add (measurable_const.mul h₂)

private theorem kacPolynomial_succ_map_eq_tail_add_C (ξ : ℕ → ℝ) (n : ℕ) :
    (kacPolynomial ξ (n+1)).map Complex.ofRealHom =
      kacTailComplexPolynomial n (fun j => ξ (j+1))+C (ξ 0:ℂ) := by
  change (∑ j ∈ Finset.range (n+1+1), C (ξ j)*X^j).map Complex.ofRealHom = _
  rw [Finset.sum_range_succ']
  simp only [kacTailComplexPolynomial,kacPolynomial,Finset.mul_sum,
    Polynomial.map_sum,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,pow_zero,mul_one,
    Complex.ofRealHom_eq_coe]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem kacPolynomial_natDegree_of_last_ne_zero {ξ : ℕ → ℝ} {n : ℕ}
    (hn : ξ n≠0) : (kacPolynomial ξ n).natDegree=n := by
  apply le_antisymm
  · unfold kacPolynomial
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · apply le_natDegree_of_ne_zero
    rwa [kacPolynomial_coeff ξ le_rfl]

theorem iidKac_ae_full_degree_of_noAtoms {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν] :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ n : ℕ, (kacPolynomial ξ n).natDegree=n := by
  apply ae_all_iff.mpr
  intro n
  have hm : MeasurePreserving (fun ξ : ℕ → ℝ => ξ n) (iidCoefficientMeasure ν) ν :=
    ⟨measurable_pi_apply n,(iidCoefficient_hasLaw ν n).map_eq⟩
  exact (hm.quasiMeasurePreserving.ae (ν.ae_ne 0)).mono
    (fun _ h => kacPolynomial_natDegree_of_last_ne_zero h)

theorem iidKac_ae_separable_of_noAtoms {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν] :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ n : ℕ, (kacPolynomial ξ n).Separable := by
  apply ae_all_iff.mpr
  intro n
  cases n with
  | zero =>
    have hm : MeasurePreserving (fun ξ : ℕ → ℝ => ξ 0) (iidCoefficientMeasure ν) ν :=
      ⟨measurable_pi_apply 0,(iidCoefficient_hasLaw ν 0).map_eq⟩
    filter_upwards [hm.quasiMeasurePreserving.ae (ν.ae_ne 0)] with ξ hξ
    simpa [kacPolynomial,separable_C] using (isUnit_iff_ne_zero.mpr hξ)
  | succ n =>
    have hm : MeasurePreserving (fun ξ : ℕ → ℝ => ξ n) (iidCoefficientMeasure ν) ν :=
      ⟨measurable_pi_apply n,(iidCoefficient_hasLaw ν n).map_eq⟩
    have hD : ∀ᵐ ξ ∂iidCoefficientMeasure ν, (kacTailComplexPolynomial n ξ).derivative≠0 :=
      (hm.quasiMeasurePreserving.ae (ν.ae_ne 0)).mono
        (fun _ h => kacTailComplexPolynomial_derivative_ne_zero h)
    have hZ := ae_atomless_constant_no_common_derivative_root (ν:=ν) (kacTailComplexPolynomial n)
      (measurable_kacTailComplexPolynomial_eval n)
      (measurable_kacTailComplexPolynomial_derivative_eval n) hD
    filter_upwards [(measurePreserving_iid_tail_and_head ν).quasiMeasurePreserving.ae hZ] with ξ hξ
    apply (separable_map Complex.ofRealHom).mp
    rw [kacPolynomial_succ_map_eq_tail_add_C ξ n]
    let P := kacTailComplexPolynomial n (fun j => ξ (j+1))
    have h : ∀ z : ℂ, (P+C (ξ 0:ℂ)).eval z=0 → (P+C (ξ 0:ℂ)).derivative.eval z≠0 := by
      simpa only [eval_add,eval_C,derivative_add,derivative_C,add_zero] using hξ
    have hp : P+C (ξ 0:ℂ)≠0 := by
      intro he
      have hh := h 0
      rw [he,eval_zero,derivative_zero] at hh
      exact hh (by simp) (by simp only [eval_zero])
    exact complexPolynomial_separable_of_no_common_derivative_root hp h

theorem iidKac_atomless_multiplicity_limit_intervals
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      HasKacLimitInterval (normalizedRootCountWithMultiplicity ξ univ) (1/Real.pi)
        (1/Real.pi+kacCriticalLevel) ∧
      HasKacLimitInterval (normalizedRootCountWithMultiplicity ξ {x | 1 < |x|}) 0 kacCriticalLevel :=
  iidKac_multiplicity_limit_intervals_of_eventually_simple hExp hme hsq
    (iidKac_ae_separable_of_noAtoms.mono (fun _ h => Eventually.of_forall (fun n =>
      Polynomial.nodup_roots (h n))))

end KacLimitSet2611
