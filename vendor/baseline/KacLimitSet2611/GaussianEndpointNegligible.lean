import KacLimitSet2611.GaussianEndpointTail
import KacLimitSet2611.GaussianFinitePrefixBound
import KacLimitSet2611.GaussianBilateralLimsupLower

/-! The portion of a finite Gaussian polynomial between the core
radius and 1 has almost surely o(log n) distinct real roots. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def finiteKacPositiveEndpointCount (n : ℕ) (ξ : ℕ → ℝ) : ℕ :=
  {y | y ∈ Icc (Real.tanh (gaussianFiniteCoreEndpoint n)) 1 ∧ kacEval ξ n y=0}.ncard

private theorem finiteKacPositiveEndpointCount_le_of_good {ε : ℝ} {n R : ℕ} {ξ : ℕ → ℝ}
    (hξ : ξ 0≠0) (hlog : 0≤Real.log ((n:ℝ)+1))
    (hsmall : ξ ∉ gaussianEndpointSamplesBad ε R n) (hprefix : ξ ∉ gaussianFinitePrefixBad n)
    (hs : finiteKacEndpointScale n (gaussianEndpointLastBox n) ≤ 1)
    (hcore : 1-finiteKacEndpointScale n (gaussianEndpointLastBox n) ≤
      Real.tanh (gaussianFiniteCoreEndpoint n)) :
    (finiteKacPositiveEndpointCount n ξ:ℝ) ≤ ε*Real.log ((n:ℝ)+1) := by
  let M := gaussianEndpointLastBox n
  let m := gaussianEndpointSamples R n
  let T := Real.sqrt ((n:ℝ)+1)
  let η (j : ℕ) := ξ j/T
  let H := 6*Real.log ((n:ℝ)+1)
  let k := gaussianEndpointRootThreshold ε n
  have hT : 0<T := by unfold T; positivity
  have hη : η 0≠0 := div_ne_zero hξ hT.ne'
  have hH : 0≤H := mul_nonneg (by norm_num) hlog
  have hpartial (l : ℕ) (hl : l ≤ n+1) : |∑ j ∈ Finset.range l, η j| ≤ H := by
    apply le_of_not_gt
    intro hl'
    have h : H < |gaussianNormalizedPrefix n l ξ| := by rw [gaussianNormalizedPrefix_eq]; exact hl'
    exact hprefix (mem_iUnion.mpr ⟨⟨l,by omega⟩,h⟩)
  have heval (y : ℝ) : kacEval η n y=kacEval ξ n y/T := by
    unfold kacEval
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold η
    ring
  let S (j : Fin (M+1)) := {y | y∈finiteKacEndpointBox n j ∧ kacEval η n y=0}
  have hcount (j : Fin (M+1)) : (S j).ncard < k := by
    apply lt_of_not_ge
    intro hj
    apply hsmall
    apply mem_iUnion.mpr
    refine ⟨j, fun i => ?_⟩
    have hh := kacEval_small_of_finiteKacEndpointBox_roots
      ((finiteKacEndpointScale_mono n (Nat.le_of_lt_succ j.isLt)).trans hs) hH hη hpartial hj
      (finiteKacEndpointSample_mem n j m i)
    rw [heval] at hh
    exact hh.trans_eq (by unfold gaussianEndpointSampleThreshold H k; ring)
  have hsub : {y | y ∈ Icc (Real.tanh (gaussianFiniteCoreEndpoint n)) 1 ∧ kacEval ξ n y=0} ⊆
      {y | y∈Icc (1-finiteKacEndpointScale n M) 1 ∧ kacEval η n y=0} := by
    rintro y ⟨hy,hyz⟩
    refine ⟨Icc_subset_Icc hcore le_rfl hy,?_⟩
    rw [heval,hyz,zero_div]
  have hfin : {y | y∈Icc (1-finiteKacEndpointScale n M) 1 ∧ kacEval η n y=0}.Finite :=
    (Polynomial.finite_setOf_isRoot (kacPolynomial_ne_zero_of_constant (n := n) hη)).subset
      (fun y hy => by change (kacPolynomial η n).eval y=0; rw [kacPolynomial_eval]; exact hy.2)
  have hsum : finiteKacPositiveEndpointCount n ξ ≤ ∑ j : Fin (M+1), (S j).ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (finiteKacEndpoint_positive_count_le hη)
  calc
    _ ≤ ((∑ j : Fin (M+1), (S j).ncard : ℕ):ℝ) := by exact_mod_cast hsum
    _ = ∑ j : Fin (M+1), ((S j).ncard : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _ : Fin (M+1), ε*Real.log ((n:ℝ)+1)/((M:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro j _
      exact (Nat.lt_ceil.mp (hcount j)).le
    _ = ε*Real.log ((n:ℝ)+1) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp

theorem gaussianCoefficient_constant_ne_zero_ae :
    ∀ᵐ ξ ∂gaussianCoefficientMeasure, ξ 0 ≠ 0 := by
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have hp : MeasurableSet {x : ℝ | x≠0} := (measurableSet_singleton (0:ℝ)).compl
  have hl := gaussianCoefficient_hasLaw 0
  have hz : ∀ᵐ x ∂gaussianCoefficientMeasure.map (gaussianCoefficient 0), x≠0 := by
    rw [hl.map_eq,ae_iff]
    simp
  exact (ae_map_iff hl.aemeasurable hp).mp hz

set_option maxHeartbeats 1000000 in
private theorem ae_finiteKacPositiveEndpointCount_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ξ : ℕ → Ω → ℕ → ℝ)
    (hξ : ∀ n, MeasurePreserving (ξ n) μ gaussianCoefficientMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      (finiteKacPositiveEndpointCount n (ξ n ω):ℝ) ≤ ε*Real.log ((n:ℝ)+1) := by
  have hlog₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨R,hR⟩ := exists_nat_ge (6/(ε*Real.log 2))
  let r := R+1
  have hr : 0 < r := Nat.succ_pos _
  have hrad : 6 ≤ (r:ℝ)*ε*Real.log 2 := by
    rw [mul_assoc,←div_le_iff₀ (mul_pos hε hlog₂)]
    exact hR.trans (Nat.cast_le.mpr (Nat.le_succ R))
  have hpre₁ (n : ℕ) : μ.real (ξ n ⁻¹' gaussianFinitePrefixBad n) =
      gaussianCoefficientMeasure.real (gaussianFinitePrefixBad n) :=
    (hξ n).measureReal_preimage (measurableSet_gaussianFinitePrefixBad n).nullMeasurableSet
  have hpre₂ (n : ℕ) : μ.real (ξ n ⁻¹' gaussianEndpointSamplesBad ε r n) =
      gaussianCoefficientMeasure.real (gaussianEndpointSamplesBad ε r n) :=
    (hξ n).measureReal_preimage (measurableSet_gaussianEndpointSamplesBad ε r n).nullMeasurableSet
  have hs₁ : Summable (fun n => μ.real (ξ n ⁻¹' gaussianFinitePrefixBad n)) := by
    simp only [hpre₁]
    exact summable_gaussianFinitePrefixBad
  have hs₂ : Summable (fun n => μ.real (ξ n ⁻¹' gaussianEndpointSamplesBad ε r n)) := by
    simp only [hpre₂]
    exact summable_gaussianEndpointSamplesBad (ε := ε) (R := r) hr hrad
  have h₁ := ae_eventually_notMem_of_summable_measureReal hs₁
  have h₂ := ae_eventually_notMem_of_summable_measureReal hs₂
  have h₄ := ae_all_iff.mpr (fun n => (hξ n).quasiMeasurePreserving.ae gaussianCoefficient_constant_ne_zero_ae)
  filter_upwards [h₁,h₂,h₄] with ω hω₁ hω₂ hω₃
  filter_upwards [hω₁,hω₂,eventually_gaussianEndpoint_covers_core_gap,
    eventually_gaussianEndpointBlockSize_bounds hr] with n hn₁ hn₂ hc hsize
  exact finiteKacPositiveEndpointCount_le_of_good (hω₃ n)
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    hn₂ hn₁ hsize.2.2.1 hc

theorem ae_finiteKacPositiveEndpointCount_div_log_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ξ : ℕ → Ω → ℕ → ℝ)
    (hξ : ∀ n, MeasurePreserving (ξ n) μ gaussianCoefficientMeasure) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (finiteKacPositiveEndpointCount n (ξ n ω):ℝ)/Real.log (n:ℝ))
      atTop (𝓝 0) := by
  have h := ae_all_iff.mpr (fun j : ℕ =>
    ae_finiteKacPositiveEndpointCount_eventually_le ξ hξ (show 0 < 1/(2*((j:ℝ)+1)) by positivity))
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j,eventually_ge_atTop (2:ℕ)] with n hn hn₂
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn₂
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hratio : Real.log ((n:ℝ)+1) ≤ 2*Real.log (n:ℝ) := by
    have hle : (n:ℝ)+1 ≤ (n:ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg (α := ℝ) n),hN]
    have hlog := Real.log_le_log (by positivity : 0<(n:ℝ)+1) hle
    simpa only [Real.log_pow,Nat.cast_ofNat] using hlog
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hln.le)]
  apply lt_of_le_of_lt _ hj
  apply (div_le_iff₀ hln).mpr
  calc
    _ ≤ (1/(2*((j:ℝ)+1)))*Real.log ((n:ℝ)+1) := hn
    _ ≤ (1/(2*((j:ℝ)+1)))*(2*Real.log (n:ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by field_simp

end KacLimitSet2611
