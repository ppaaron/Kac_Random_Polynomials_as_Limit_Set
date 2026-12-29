import KacLimitSet2611.FiniteProductBlockSum
import KacLimitSet2611.StandardizedConvolutionCDFRate
import KacLimitSet2611.GaussianFinFourierKernel

/-! Uniform moment bounds for differences of normalized block sums,
independent of how their two finite vectors are coupled. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

theorem integral_exp_abs_sub_le_of_marginal_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {a : ℝ} (ha : 0 ≤ a)
    (hXI : Integrable (fun ω => Real.exp ((2*a)*|X ω|)) μ)
    (hYI : Integrable (fun ω => Real.exp ((2*a)*|Y ω|)) μ) :
    Integrable (fun ω => Real.exp (a*|X ω-Y ω|)) μ ∧
      (∫ ω,Real.exp (a*|X ω-Y ω|) ∂μ) ≤
        ((∫ ω,Real.exp ((2*a)*|X ω|) ∂μ)+(∫ ω,Real.exp ((2*a)*|Y ω|) ∂μ))/2 := by
  let V (ω : Ω) := Real.exp ((2*a)*|X ω|)
  let W (ω : Ω) := Real.exp ((2*a)*|Y ω|)
  have hB (ω : Ω) : Real.exp (a*|X ω-Y ω|)≤(V ω+W ω)/2 := calc
    _ ≤ Real.exp (a*(|X ω|+|Y ω|)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_sub _ _) ha)
    _ = Real.exp (a*|X ω|)*Real.exp (a*|Y ω|) := by rw [mul_add,Real.exp_add]
    _ ≤ _ := by
      have h := sq_nonneg (Real.exp (a*|X ω|)-Real.exp (a*|Y ω|))
      unfold V W
      rw [mul_assoc,mul_assoc,two_mul (a*|X ω|),two_mul (a*|Y ω|),Real.exp_add,Real.exp_add]
      nlinarith only [h]
  have hD : Integrable (fun ω => (V ω+W ω)/2) μ := (hXI.add hYI).div_const _
  have hInt : Integrable (fun ω => Real.exp (a*|X ω-Y ω|)) μ := by
    refine hD.mono' ((hX.sub hY).abs.const_mul a).exp.aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hB ω
  refine ⟨hInt,(integral_mono hInt hD hB).trans_eq ?_⟩
  rw [integral_div,integral_add (show Integrable V μ from hXI) (show Integrable W μ from hYI)]

theorem integrable_and_integral_normalizedFiniteBlockSum
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hI : Integrable (id : ℝ→ℝ) ν) (d : ℕ) :
    Integrable (@normalizedFiniteBlockSum d) (Measure.infinitePi (fun _ : Fin d => ν)) ∧
      (∫ x, normalizedFiniteBlockSum x ∂Measure.infinitePi (fun _ : Fin d => ν)) =
        (d:ℝ)*(∫ x : ℝ,x ∂ν)/Real.sqrt (d:ℝ) := by
  let μ := Measure.infinitePi (fun _ : Fin d => ν)
  have h (i : Fin d) : MeasurePreserving (fun x : Fin d → ℝ => x i) μ ν :=
    ⟨measurable_pi_apply i,Measure.infinitePi_map_eval _ i⟩
  have hV (i : Fin d) : Integrable (fun x : Fin d → ℝ => x i) μ := by
    have hh : Integrable id (μ.map (fun x : Fin d → ℝ => x i)) := by rwa [(h i).map_eq]
    exact hh.comp_measurable (h i).measurable
  refine ⟨(integrable_finset_sum _ (fun i _ => hV i)).div_const _,?_⟩
  simp only [normalizedFiniteBlockSum,integral_div]
  rw [integral_finset_sum _ (fun i _ => hV i)]
  have hh (i : Fin d) : (∫ x : Fin d → ℝ,x i ∂μ) = ∫ x : ℝ,x ∂ν := by
    have hp := integral_map (μ:=μ) (f:=id) (h i).measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [(h i).map_eq] at hp
    exact hp.symm
  simp only [hh,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem exists_uniform_coupled_normalized_error_abs_exp
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x, x ∂ν)=0) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ d > (0:ℕ),
      ∀ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) →
        P.map Prod.snd = standardGaussianFinProduct d →
        let U (p : (Fin d → ℝ) × (Fin d → ℝ)) :=
          normalizedFiniteBlockSum p.1 - normalizedFiniteBlockSum p.2
        Integrable (fun p => Real.exp (a*|U p|)) P ∧
          (∫ p,Real.exp (a*|U p|) ∂P) ≤ B ∧ (∫ p,U p ∂P)=0 := by
  obtain ⟨b,hb,B,hB,h⟩ := exists_uniform_normalizedConvolutionLaw_abs_exp hExp hmean
  obtain ⟨g,hg,hG⟩ := hasAbsoluteExponentialMoment_standardGaussian
  let a := min b g/2
  let J := ∫ z, Real.exp (g*|z|) ∂gaussianReal 0 1
  have ha : 0 < a := div_pos (lt_min hb hg) (by norm_num)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨a,ha,B+J,by linarith only [hB,hJ],?_⟩
  intro d hd P hP₁ hP₂
  dsimp only
  let T : (Fin d → ℝ) → ℝ := normalizedFiniteBlockSum
  let X := T ∘ (Prod.fst : (Fin d → ℝ) × (Fin d → ℝ) → Fin d → ℝ)
  let Y := T ∘ (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → Fin d → ℝ)
  have hXm : Measurable X := (measurable_normalizedFiniteBlockSum d).comp measurable_fst
  have hYm : Measurable Y := (measurable_normalizedFiniteBlockSum d).comp measurable_snd
  have hX : P.map X=normalizedConvolutionLaw ν d := by
    change P.map (T ∘ Prod.fst) = _
    rw [← Measure.map_map (show Measurable T from measurable_normalizedFiniteBlockSum d) measurable_fst,hP₁]
    exact map_normalizedFiniteBlockSum ν d
  have hY : P.map Y=gaussianReal 0 1 := by
    change P.map (T ∘ Prod.snd) = _
    rw [← Measure.map_map (show Measurable T from measurable_normalizedFiniteBlockSum d) measurable_snd,hP₂]
    exact (map_normalizedFiniteBlockSum (gaussianReal 0 1) d).trans
      (normalizedConvolutionLaw_standardGaussian hd)
  have hLower {μ : Measure ℝ} {c : ℝ} (hc : 2*a≤c)
      (hI : Integrable (fun z => Real.exp (c*|z|)) μ) :
      Integrable (fun z => Real.exp ((2*a)*|z|)) μ ∧
      (∫ z,Real.exp ((2*a)*|z|) ∂μ) ≤ (∫ z,Real.exp (c*|z|) ∂μ) := by
    have hbd (z : ℝ) : Real.exp ((2*a)*|z|)≤Real.exp (c*|z|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    have hL : Integrable (fun z => Real.exp ((2*a)*|z|)) μ := by
      refine hI.mono' (by fun_prop) (ae_of_all _ (fun z => ?_))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hbd z
    exact ⟨hL,integral_mono hL hI hbd⟩
  have hLA : (2*a) = min b g := by unfold a; ring
  obtain ⟨hXI,hXB⟩ := hLower (hLA.trans_le (min_le_left _ _)) (h d hd).1
  obtain ⟨hYI,hYB⟩ := hLower (hLA.trans_le (min_le_right _ _)) hG
  have hProbe : Measurable (fun z : ℝ => Real.exp ((2*a)*|z|)) := by fun_prop
  have lift {W : ((Fin d→ℝ) × (Fin d→ℝ))→ℝ} (hW : Measurable W)
      {μ : Measure ℝ} (hMap : P.map W=μ)
      (hI : Integrable (fun z => Real.exp ((2*a)*|z|)) μ) :
      Integrable (fun p => Real.exp ((2*a)*|W p|)) P ∧
      (∫ p,Real.exp ((2*a)*|W p|) ∂P)=(∫ z,Real.exp ((2*a)*|z|) ∂μ) := by
    refine ⟨?_,?_⟩
    · change Integrable ((fun z : ℝ => Real.exp ((2*a)*|z|)) ∘ W) P
      rwa [← integrable_map_measure hProbe.aestronglyMeasurable hW.aemeasurable,hMap]
    · have hh := integral_map (μ:=P) hW.aemeasurable hProbe.aestronglyMeasurable
      rw [hMap] at hh
      exact hh.symm
  obtain ⟨hXi,hXe⟩ := lift hXm hX hXI
  obtain ⟨hYi,hYe⟩ := lift hYm hY hYI
  obtain ⟨hI,hBd⟩ := integral_exp_abs_sub_le_of_marginal_moments hXm hYm ha.le hXi hYi
  refine ⟨hI,hBd.trans ?_,?_⟩
  · rw [hXe,hYe]
    have hh := add_le_add (hXB.trans (h d hd).2) hYB
    change _≤B+J
    exact (div_le_div_of_nonneg_right hh (by norm_num)).trans
      (by linarith only [hB,hJ])
  · have hnuI : Integrable (id : ℝ→ℝ) ν := by
      simpa only [pow_one] using hasAbsoluteExponentialMoment_integrable_pow hExp 1
    have hgaI : Integrable (id : ℝ→ℝ) (gaussianReal 0 1) := by
      simpa only [pow_one] using
        hasAbsoluteExponentialMoment_integrable_pow hasAbsoluteExponentialMoment_standardGaussian 1
    obtain ⟨hTi,hTmean⟩ := integrable_and_integral_normalizedFiniteBlockSum hnuI d
    obtain ⟨hGi,hGmean⟩ := integrable_and_integral_normalizedFiniteBlockSum hgaI d
    have hMp₁ : MeasurePreserving Prod.fst P (Measure.infinitePi (fun _ : Fin d => ν)) :=
      ⟨measurable_fst,hP₁⟩
    have hMp₂ : MeasurePreserving Prod.snd P (standardGaussianFinProduct d) :=
      ⟨measurable_snd,hP₂⟩
    have hTI : Integrable T (P.map Prod.fst) := by rwa [hP₁]
    have hGI : Integrable T (P.map Prod.snd) := by rwa [hP₂]
    have hIst : Integrable X P := hTI.comp_measurable hMp₁.measurable
    have hIsd : Integrable Y P := hGI.comp_measurable hMp₂.measurable
    have hEx : (∫ p,X p ∂P) = ∫ x,T x ∂Measure.infinitePi (fun _ : Fin d => ν) := by
      have hh := integral_map hMp₁.measurable.aemeasurable hTI.aestronglyMeasurable
      rw [hP₁] at hh
      exact hh.symm
    have hEy : (∫ p,Y p ∂P) = ∫ x,T x ∂standardGaussianFinProduct d := by
      have hh := integral_map hMp₂.measurable.aemeasurable hGI.aestronglyMeasurable
      rw [hP₂] at hh
      exact hh.symm
    change (∫ p,X p-Y p ∂P)=0
    rw [integral_sub hIst hIsd,hEx,hEy]
    change (∫ x,normalizedFiniteBlockSum x ∂Measure.infinitePi (fun _ : Fin d => ν)) -
      (∫ x,normalizedFiniteBlockSum x ∂Measure.infinitePi (fun _ : Fin d => gaussianReal 0 1))=0
    rw [hTmean,hGmean,hmean,integral_id_gaussianReal]
    simp

end KacLimitSet2611

