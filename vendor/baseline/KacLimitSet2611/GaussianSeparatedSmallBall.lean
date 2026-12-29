import KacLimitSet2611.GaussianPathJetDensity
import KacLimitSet2611.GaussianRegressionJetCovariance
import KacLimitSet2611.GaussianValueMoments
import KacLimitSet2611.GaussianStationaryCounts

/-! Joint bounds for sampled Gaussian values and sampled value–derivative
pairs, using the exact determinants of their covariance matrices. -/
open Matrix MeasureTheory Set ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace KacLimitSet2611

theorem measureReal_small_box_of_centeredGaussianPDF {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {F : Ω → ι → ℝ} (hF : Measurable F)
    {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (hlaw : μ.map F=(volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x)))
    {D ε : ℝ} (hD : 0<D) (hdet : D^2≤C.det) (hε : 0≤ε) :
    μ.real {ω | ∀ i, |F ω i|≤ε} ≤ D⁻¹*(2*ε)^Fintype.card ι := by
  let S := Icc (fun _ : ι => -ε) (fun _ => ε)
  have hS : MeasurableSet S := measurableSet_Icc
  have he : {ω | ∀ i, |F ω i|≤ε}=F ⁻¹' S := by
    ext ω
    simp only [S,mem_setOf_eq,mem_preimage,mem_Icc,Pi.le_def,abs_le]
    exact forall_and
  have hd : D≤Real.sqrt C.det := by rw [←Real.sqrt_sq hD.le]; exact Real.sqrt_le_sqrt hdet
  have hp : (Real.sqrt (2*Real.pi))⁻¹≤1 :=
    inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three]))
  have hpdf (x : ι → ℝ) : centeredGaussianPDF C x≤D⁻¹ := by
    have hq := hC.inv.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at hq
    unfold centeredGaussianPDF
    apply (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith only [hq]))).trans
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hp)).trans (inv_anti₀ hD hd)
  have hbound : (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x)) ≤
      ENNReal.ofReal D⁻¹ • volume := by
    rw [←withDensity_const]
    exact withDensity_mono (ae_of_all _ (fun x => ENNReal.ofReal_le_ofReal (hpdf x)))
  have hv : (volume : Measure (ι → ℝ)).real S=(2*ε)^Fintype.card ι := by
    unfold S Measure.real
    rw [Real.volume_Icc_pi_toReal (fun _ => by linarith)]
    simp only [show ε- -ε=2*ε by ring,Finset.prod_const,Finset.card_univ]
  have hfin : (volume : Measure (ι → ℝ)) S ≠ ∞ := (isCompact_Icc : IsCompact S).measure_ne_top
  rw [he,measureReal_def,←Measure.map_apply hF hS,hlaw]
  have h := hbound S
  rw [Measure.smul_apply,smul_eq_mul] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤D⁻¹)] at h'
  change _ ≤ D⁻¹*(volume : Measure (ι → ℝ)).real S at h'
  simpa only [hv] using h'

theorem sechCovarianceMatrix_det_lower_of_separation {m : ℕ} (u : Fin m → ℝ) {d : ℝ}
    (hd : 0≤d) (hsep : ∀ i j, i<j → d≤u j-u i) :
    ((Real.tanh d)^(m*m))^2≤(sechCovarianceMatrix u).det := by
  let q := Real.tanh d
  have hq : 0≤q := by simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone hd
  have hq' : q^2≤1 := pow_le_one₀ hq (Real.tanh_lt_one _).le
  have hprod (i : Fin m) : (q^2)^m≤
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => i<j), Real.tanh (u j-u i)^2 := by
    have hcard : (Finset.univ.filter (fun j : Fin m => i<j)).card ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun j : Fin m => i<j))
    apply (pow_le_pow_of_le_one (sq_nonneg q) hq' hcard).trans
    simpa only [Finset.prod_const] using Finset.prod_le_prod (fun _ _ => sq_nonneg q)
      (fun j hj => pow_le_pow_left₀ hq (real_tanh_strictMono.monotone (hsep i j (Finset.mem_filter.mp hj).2)) 2)
  change (q^(m*m))^2 ≤ _
  rw [sechCovarianceMatrix_det_pair_product,show (q^(m*m))^2=((q^2)^m)^m by
    simp only [←pow_mul]; congr 1; ring]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod (s := (Finset.univ : Finset (Fin m))) (f := fun _ => (q^2)^m)
      (fun _ _ => by positivity) (fun i _ => hprod i)

theorem gaussianPathJetCovariance_det_eq_fourth_power {m : ℕ} (u : Fin m → ℝ)
    (hu : Function.Injective u) :
    (gaussianPathJetCovariance u).det=(sechCovarianceMatrix u).det^4 := by
  obtain ⟨B,hB⟩ := gaussianPathJetCovariance_eq_regression_shear u hu
  have hprod : (∏ i, gaussianRegressionDerivativeScale u i)^2=(sechCovarianceMatrix u).det^2 := by
    rw [←sq_abs (∏ i, gaussianRegressionDerivativeScale u i),Finset.abs_prod,
      prod_abs_gaussianRegressionDerivativeScale_eq_det hu]
  have hr : (gaussianRegressionDerivativeCovariance u).det=(sechCovarianceMatrix u).det^3 := by
    rw [gaussianRegressionDerivativeCovariance,det_mul,det_mul,det_diagonal,
      show (∏ i, gaussianRegressionDerivativeScale u i)*(sechCovarianceMatrix u).det*
          (∏ i, gaussianRegressionDerivativeScale u i) =
        (∏ i, gaussianRegressionDerivativeScale u i)^2*(sechCovarianceMatrix u).det by ring,hprod]
    ring
  rw [hB,det_mul,det_mul,det_transpose]
  simp only [det_fromBlocks_zero₁₂,det_one,one_mul,mul_one,hr]
  ring

private theorem strictMono_of_positive_gaps {m : ℕ} {u : Fin m → ℝ} {d : ℝ} (hd : 0<d)
    (hu : ∀ i j, i<j → d≤u j-u i) : StrictMono u :=
  fun i j hij => sub_pos.mp (hd.trans_le (hu i j hij))

theorem gaussianRegularValues_small_box_of_separated {m : ℕ} (u : Fin m → ℝ) {d ε : ℝ}
    (hd : 0<d) (hsep : ∀ i j, i<j → d≤u j-u i) (hε : 0≤ε) :
    gaussianCoefficientMeasure.real {ω | ∀ i, |gaussianRegularProcess (u i) ω|≤ε} ≤
      ((Real.tanh d)^(m*m))⁻¹*(2*ε)^m := by
  let F (ω : ℕ → ℝ) := fun i => gaussianRegularProcess (u i) ω
  have hC := sechCovarianceMatrix_posDef (strictMono_of_positive_gaps hd hsep).injective
  have hF : Measurable F := measurable_pi_lambda _ (fun i => measurable_gaussianRegularProcess (u i))
  have hL := gaussian_centered_vector_map_eq_multivariate (gaussianRegularValues_hasGaussianLaw u)
    (fun i => gaussianRegularProcess_mean (u i)) hC.posSemidef
    (fun i j => gaussianRegularProcess_covariance (u i) (u j))
  rw [multivariateGaussian_zero_map_eq_centeredGaussianPDF hC] at hL
  have hq : 0<Real.tanh d := by simpa only [Real.tanh_zero] using real_tanh_strictMono hd
  simpa only [F,Fintype.card_fin] using measureReal_small_box_of_centeredGaussianPDF hF hC hL
    (pow_pos hq _) (sechCovarianceMatrix_det_lower_of_separation u hd.le hsep) hε

theorem gaussianRegularJets_small_box_of_separated {m : ℕ} (u : Fin m → ℝ) {d ε : ℝ}
    (hd : 0<d) (hsep : ∀ i j, i<j → d≤u j-u i) (hε : 0≤ε) :
    gaussianCoefficientMeasure.real
      {ω | (∀ i, |gaussianRegularProcess (u i) ω|≤ε) ∧ (∀ i, |gaussianRegularDeriv (u i) ω|≤ε)} ≤
      (((Real.tanh d)^(m*m))^4)⁻¹*(2*ε)^(m+m) := by
  let F (ω : ℕ → ℝ) := fun i => gaussianJet (Sum.map u u i) ω
  have hu := (strictMono_of_positive_gaps hd hsep).injective
  have hC := gaussianPathJetCovariance_posDef u hu
  have hF : Measurable F := measurable_pi_lambda _ (fun i => measurable_gaussianJet _)
  have hq : 0<Real.tanh d := by simpa only [Real.tanh_zero] using real_tanh_strictMono hd
  let D := (Real.tanh d)^(m*m)
  have hD : 0<D := pow_pos hq _
  have hdet : (D^4)^2≤(gaussianPathJetCovariance u).det := by
    rw [gaussianPathJetCovariance_det_eq_fourth_power u hu,show (D^4)^2=(D^2)^4 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (sechCovarianceMatrix_det_lower_of_separation u hd.le hsep) _
  have h := measureReal_small_box_of_centeredGaussianPDF hF hC
    (gaussianPathJet_map_eq_centeredGaussianPDF u hu) (pow_pos hD _) hdet hε
  have he : {ω | ∀ i, |F ω i|≤ε} =
      {ω | (∀ i, |gaussianRegularProcess (u i) ω|≤ε) ∧ (∀ i, |gaussianRegularDeriv (u i) ω|≤ε)} := by
    ext ω
    simp only [F,mem_setOf_eq,Sum.forall,Sum.map_inl,Sum.map_inr,gaussianJet]
    rfl
  simpa only [he,D,Fintype.card_sum,Fintype.card_fin] using h

end KacLimitSet2611
