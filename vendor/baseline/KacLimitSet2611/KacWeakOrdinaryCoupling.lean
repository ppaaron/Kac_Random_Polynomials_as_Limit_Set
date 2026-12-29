import KacLimitSet2611.FractionalQuantileQuadraticRate
import KacLimitSet2611.GrowingBlockPowerPrefix
import KacLimitSet2611.WeakCoefficientEnvelope
import KacLimitSet2611.DyadicPrefixVariance
import KacLimitSet2611.KacBilateralBlockRates

/-! Independent finite quantile couplings yield a strong approximation
for ordinary forward prefixes under the original finite moment. -/
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem exists_kacOrdinaryPowerPrefixCoupling_of_fractional_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0<γ) (hγ₁ : γ≤1)
    (hMoment : Integrable (fun x : ℝ => |x|^(2+γ)) ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ ρ η : ℝ, 0<η ∧ η≤1/2 ∧
      ∃ μ : Measure (KacBlockPairPath (weakCouplingBlockLength ρ)),
        IsProbabilityMeasure μ ∧
        ∃ (X G : KacBlockPairPath (weakCouplingBlockLength ρ) → ℕ → ℝ),
          MeasurePreserving X μ (iidCoefficientMeasure ν) ∧
          MeasurePreserving G μ gaussianCoefficientMeasure ∧
          ∀ᵐ ω ∂μ, ∃ C > (0:ℝ), ∀ n : ℕ,
            |kacSignedPrefixDifference (X ω) (G ω) 1 n| ≤ C*((n:ℝ)+1)^(1/2-η) := by
  let p := 2+γ
  let s := γ/256
  let τ := (1/p+1/2)/2
  let ρ := (1/2-τ)/2
  let κ := ρ*s/8
  let η := κ/4
  have hp : 2 < p := by dsimp [p]; linarith
  have hp₀ : 0<p := by linarith
  have hs : 0<s := by dsimp [s]; positivity
  have hs₁ : s≤1 := by dsimp [s]; linarith
  have hτ : 0≤τ := by dsimp [τ]; positivity
  have hτ₁ : τ < 1/2 := by
    have h : 1/p < (1:ℝ)/2 := one_div_lt_one_div_of_lt (by norm_num) hp
    dsimp [τ]
    linarith
  have hτp : 1<τ*p := by
    have he : τ*p=(1+p/2)/2 := by dsimp [τ]; field_simp [hp₀.ne']
    linarith only [he,hp]
  have hρ : 0<ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ≤1 := by dsimp [ρ]; linarith
  have hκ : 0<κ := by dsimp [κ]; positivity
  have hκ₁ : κ≤1 := by
    have h : ρ*s ≤ 1 := (mul_le_of_le_one_right hρ.le hs₁).trans hρ₁
    dsimp [κ]
    linarith
  have hη : 0<η := by dsimp [η]; positivity
  have hη₁ : η≤1/2 := by dsimp [η]; linarith
  have hErrExp : ρ+τ ≤ 1/2-η := by
    have he : ρ+τ = 1/2-ρ := by dsimp [ρ]; ring
    have h := mul_le_of_le_one_right hρ.le hs₁
    dsimp [η,κ]
    linarith only [he,h,hρ]
  let d := weakCouplingBlockLength ρ
  let hd := weakCouplingBlockLength_pos ρ
  let Ω := KacBlockPairPath d
  obtain ⟨C,hC,hq⟩ := exists_standardized_quantile_quadratic_rate_of_fractional_moment
    hγ hγ₁ hMoment hmean hsq
  choose P hP hP₁ hP₂ hEq using
    (fun k : ℕ => exists_iid_gaussian_finiteBlock_quantile_coupling (ν:=ν) (hd k))
  letI : ∀ k, IsProbabilityMeasure (P k) := hP
  let μ : Measure Ω := infinitePi P
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let X (ω : Ω) := concatenateGrowingBlocks hd (fun k => (ω k).1)
  let G (ω : Ω) := concatenateGrowingBlocks hd (fun k => (ω k).2)
  have hX : MeasurePreserving X μ (iidCoefficientMeasure ν) :=
    measurePreserving_concatenateGrowingBlocks hd P (fun _ => Prod.fst)
      (fun k => ⟨measurable_fst,hP₁ k⟩)
  have hG' : MeasurePreserving G μ (iidCoefficientMeasure (gaussianReal 0 1)) :=
    measurePreserving_concatenateGrowingBlocks hd P (fun _ => Prod.snd) (fun k =>
      ⟨measurable_snd,hP₂ k⟩)
  have hG : MeasurePreserving G μ gaussianCoefficientMeasure := hG'
  let B (k : ℕ) (ω : Ω) := finiteBlockTotalError (ω k)
  have hB (k : ℕ) : Measurable (B k) :=
    (measurable_finiteBlockTotalError (d k)).comp (measurable_pi_apply k)
  have hI : iIndepFun B μ :=
    iIndepFun_infinitePi (P:=P) (X:=fun k => @finiteBlockTotalError (d k))
      (fun k => measurable_finiteBlockTotalError (d k))
  have hMom (k : ℕ) := finiteBlockTotalError_moments (hd k) hmean hsq (hP₁ k) (hP₂ k)
  have hE (k : ℕ) : HasLaw (fun ω : Ω => ω k) (P k) μ :=
    ⟨(measurable_pi_apply k).aemeasurable,infinitePi_map_eval P k⟩
  have hB₁ (k : ℕ) : (∫ ω,B k ω ∂μ)=0 :=
    ((hE k).integral_comp (measurable_finiteBlockTotalError (d k)).aestronglyMeasurable).trans (hMom k).2.1
  have hBv (k : ℕ) : (∫ ω,(B k ω)^2 ∂μ) =
      (∫ z,(finiteBlockTotalError z)^2 ∂P k) :=
    (hE k).integral_comp ((measurable_finiteBlockTotalError (d k)).pow_const 2).aestronglyMeasurable
  have hB₂ (k : ℕ) : MemLp (B k) 2 μ := by
    exact (hMom k).1.comp_measurePreserving (measurePreserving_evaluate_coupling_block P k)
  have hSq (k : ℕ) : (∫ ω,(B k ω)^2 ∂μ) ≤ C*(d k:ℝ)^(1-s) := by
    rw [hBv k,(hMom k).2.2,hEq k]
    have hdk : 0 < (d k:ℝ) := Nat.cast_pos.mpr (hd k)
    have h := hq (d k) (hd k)
    rw [show -γ/256 = -s by dsimp [s]; ring] at h
    refine (mul_le_mul_of_nonneg_left h hdk.le).trans_eq ?_
    rw [mul_left_comm]
    congr 1
    calc
      _ = (d k:ℝ)^(1:ℝ)*(d k:ℝ)^(-s) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hdk]; congr 1
  let J (n : ℕ) := (growingBlockCoordinate hd n).1
  have hJ : Monotone J := fun _ _ h => growingBlockCoordinate_monotone hd h
  have hSum : ∀ᶠ n : ℕ in atTop, (∑ k∈range (J n),∫ ω,(B k ω)^2 ∂μ) ≤ 4*C*(n:ℝ)^(1-κ) := by
    filter_upwards [eventually_weakCouplingBlock_variance_sum_le hρ.le hρ₁ hs.le hs₁] with n hn
    calc
      _ ≤ ∑ k∈range (J n),C*(d k:ℝ)^(1-s) := Finset.sum_le_sum (fun k _ => hSq k)
      _ = C*(∑ k∈range (J n),(d k:ℝ)^(1-s)) := (Finset.mul_sum _ _ _).symm
      _ ≤ C*(4*(n:ℝ)^(1-κ)) := mul_le_mul_of_nonneg_left hn hC.le
      _ = _ := by ring
  have hMax := ae_eventually_prefix_le_of_polynomial_variance hB hB₂ hB₁ hI hJ hκ hκ₁
    hSum
  have hXp := hX.quasiMeasurePreserving.ae (ae_iidCoefficient_rpow_envelope hp₀ hτ hτp hMoment)
  have hGp := hG'.quasiMeasurePreserving.ae (ae_iidCoefficient_rpow_envelope hp₀ hτ hτp
    (integrable_abs_rpow_standardGaussian_of_le_three hp₀ (by dsimp [p]; linarith)))
  refine ⟨ρ,η,hη,hη₁,μ,inferInstance,X,G,hX,hG,?_⟩
  filter_upwards [hMax,hXp,hGp] with ω hMaxω ⟨A,hA,hAω⟩ ⟨K,hK,hKω⟩
  exact exists_power_prefix_bound_of_complete_blocks hρ.le hτ hErrExp hA hK
    (fun i => (ω i).1) (fun i => (ω i).2) hAω hKω hMaxω

end KacLimitSet2611

