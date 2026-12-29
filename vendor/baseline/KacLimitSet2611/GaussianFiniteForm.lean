import KacLimitSet2611.GaussianCoefficientL2
import KacLimitSet2611.GaussianDerivCovariance
import KacLimitSet2611.GaussianFiniteLinear
import KacLimitSet2611.GaussianVectorCovariance
import KacLimitSet2611.CenteredGaussianDensity

/-! Finite linear forms of the coordinates with their actual joint law. -/
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators RealInnerProductSpace ENNReal

namespace KacLimitSet2611

def gaussianFiniteForm {N : ℕ} (a : Fin N → ℝ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ j, a j*ξ j

private noncomputable def gaussianFiniteFormL2 {N : ℕ} (a : Fin N → ℝ) :
    Lp ℝ 2 gaussianCoefficientMeasure :=
  ∑ j, a j • gaussianCoefficientL2 j

private theorem gaussianFiniteFormL2_ae {N : ℕ} (a : Fin N → ℝ) :
    gaussianFiniteFormL2 a =ᵐ[gaussianCoefficientMeasure] gaussianFiniteForm a := by
  filter_upwards [l2_weighted_finset_sum_ae Finset.univ a (fun j => gaussianCoefficientL2 j),
    ae_all_iff.mpr (fun j : Fin N => gaussianCoefficientL2_ae j)] with ξ hξ hj
  simpa only [gaussianFiniteFormL2,gaussianFiniteForm,gaussianCoefficient,hj] using hξ

theorem measurable_gaussianFiniteForm {N : ℕ} (a : Fin N → ℝ) :
    Measurable (gaussianFiniteForm a) := by
  unfold gaussianFiniteForm
  apply Finset.measurable_sum _
  intro j _
  exact (show Measurable (fun ξ : ℕ → ℝ => ξ j.val) from measurable_pi_apply j.val).const_mul (a j)

theorem hasGaussianLaw_gaussianFiniteForm {N : ℕ} (a : Fin N → ℝ) :
    HasGaussianLaw (gaussianFiniteForm a) gaussianCoefficientMeasure :=
  (gaussianL2_sum_independent (fun j => gaussianCoefficientL2 (j:Fin N))
    (fun j => gaussianCoefficientL2_gaussian j)
    (gaussianCoefficientL2_independent.precomp Fin.val_injective) a).congr
      (gaussianFiniteFormL2_ae a)

theorem integral_gaussianFiniteForm {N : ℕ} (a : Fin N → ℝ) :
    (∫ ξ, gaussianFiniteForm a ξ ∂gaussianCoefficientMeasure) = 0 := by
  unfold gaussianFiniteForm
  have hi (j : Fin N) : Integrable (gaussianCoefficient j) gaussianCoefficientMeasure :=
    (gaussianCoefficient_memLp j).integrable (by norm_num)
  change (∫ ξ, ∑ j : Fin N, a j*gaussianCoefficient j ξ ∂gaussianCoefficientMeasure)=0
  rw [integral_finset_sum _ (fun j _ => (hi j).const_mul (a j))]
  simp only [integral_const_mul,gaussianCoefficient_mean,mul_zero,Finset.sum_const_zero]

theorem covariance_gaussianFiniteForm {N : ℕ} (a b : Fin N → ℝ) :
    covariance (gaussianFiniteForm a) (gaussianFiniteForm b) gaussianCoefficientMeasure = ∑ j, a j*b j := by
  rw [←covariance_congr_ae_real (gaussianFiniteFormL2_ae a) (gaussianFiniteFormL2_ae b),
    l2_covariance_eq,integral_congr_ae (gaussianFiniteFormL2_ae a),integral_gaussianFiniteForm,
    zero_mul,sub_zero,gaussianFiniteFormL2,gaussianFiniteFormL2,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,gaussianCoefficientL2_inner,
    Fin.val_inj]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem gaussianFiniteForm_map_eq_gaussianReal {N : ℕ} (a : Fin N → ℝ) :
    gaussianCoefficientMeasure.map (gaussianFiniteForm a) =
      gaussianReal 0 ⟨∑ j, (a j)^2,Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩ := by
  have h := (hasGaussianLaw_gaussianFiniteForm a).isGaussian_map.eq_gaussianReal
  have ha := (hasGaussianLaw_gaussianFiniteForm a).aemeasurable
  rw [integral_map ha aestronglyMeasurable_id,variance_map aemeasurable_id ha] at h
  simp only [Function.id_comp,id_eq,integral_gaussianFiniteForm] at h
  have hvar : variance (gaussianFiniteForm a) gaussianCoefficientMeasure = ∑ j, (a j)^2 := by
    rw [←covariance_self ha]
    simpa only [pow_two] using covariance_gaussianFiniteForm a a
  simpa only [hvar,Real.toNNReal_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] using h

theorem gaussianFiniteMatrix_law_density {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (A : Matrix ι (Fin N) ℝ) (hA : (A*A.transpose).PosDef) :
    gaussianCoefficientMeasure.map (fun ξ i => gaussianFiniteForm (A i) ξ) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF (A*A.transpose) x)) := by
  have hg : HasGaussianLaw (fun ξ i => gaussianFiniteForm (A i) ξ) gaussianCoefficientMeasure := by
    apply gaussian_pi_of_linearCombinations _ (fun i => (measurable_gaussianFiniteForm (A i)).aemeasurable)
    intro c
    convert hasGaussianLaw_gaussianFiniteForm (fun j => ∑ i, c i*A i j) using 1
    funext ξ
    unfold gaussianFiniteForm
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  have hcov (i j : ι) : covariance (gaussianFiniteForm (A i)) (gaussianFiniteForm (A j))
      gaussianCoefficientMeasure=(A*A.transpose) i j := by
    rw [covariance_gaussianFiniteForm]
    rfl
  exact (gaussian_centered_vector_map_eq_multivariate hg (fun i => integral_gaussianFiniteForm (A i))
    hA.posSemidef hcov).trans (multivariateGaussian_zero_map_eq_centeredGaussianPDF hA)

theorem gaussianFiniteMatrix_small_box_le {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (hA : (A*A.transpose).PosDef) {D ε : ℝ}
    (hD : 0 < D) (hdet : D^2 ≤ (A*A.transpose).det) (hε : 0 ≤ ε) :
    gaussianCoefficientMeasure.real {ξ | ∀ i, |gaussianFiniteForm (A i) ξ| ≤ ε} ≤
      D⁻¹ * (2*ε)^m := by
  let C := A*A.transpose
  let S := Icc (fun _ : Fin m => -ε) (fun _ => ε)
  let F (ξ : ℕ → ℝ) := fun i => gaussianFiniteForm (A i) ξ
  have hF : Measurable F := measurable_pi_lambda _ (fun i => measurable_gaussianFiniteForm (A i))
  have he : {ξ | ∀ i, |gaussianFiniteForm (A i) ξ| ≤ ε}=F ⁻¹' S := by
    ext ξ
    simp only [F,S,mem_setOf_eq,mem_preimage,mem_Icc,Pi.le_def,abs_le]
    exact forall_and
  have hCs : D ≤ Real.sqrt C.det := by
    rw [←Real.sqrt_sq hD.le]
    exact Real.sqrt_le_sqrt hdet
  have hp : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three]))
  have hp' (x : Fin m → ℝ) : centeredGaussianPDF C x ≤ D⁻¹ := by
    have hi : C⁻¹.PosDef := hA.inv
    have hq := hi.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at hq
    unfold centeredGaussianPDF
    simp only [Fintype.card_fin]
    apply (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith only [hq]))).trans
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hp)).trans (inv_anti₀ hD hCs)
  have hv : (volume : Measure (Fin m → ℝ)).real S=(2*ε)^m := by
    unfold S Measure.real
    rw [Real.volume_Icc_pi_toReal (fun _ => by linarith)]
    simp only [show ε- -ε=2*ε by ring,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [he,measureReal_def,←Measure.map_apply hF (show MeasurableSet S from measurableSet_Icc)]
  change ((gaussianCoefficientMeasure.map F) S).toReal ≤ _
  rw [gaussianFiniteMatrix_law_density A hA,withDensity_apply _ (show MeasurableSet S from measurableSet_Icc)]
  have hbound : (∫⁻ x in S, ENNReal.ofReal (centeredGaussianPDF C x)) ≤
      ENNReal.ofReal D⁻¹ * volume S := by
    have hh := lintegral_mono (μ := (volume : Measure (Fin m → ℝ)).restrict S)
      (fun x => ENNReal.ofReal_le_ofReal (hp' x))
    simpa only [lintegral_const,Measure.restrict_apply_univ] using hh
  have hfin : (volume : Measure (Fin m → ℝ)) S ≠ ∞ :=
    (isCompact_Icc : IsCompact S).measure_ne_top
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbound
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤D⁻¹),←measureReal_def,hv] at h'

end KacLimitSet2611
