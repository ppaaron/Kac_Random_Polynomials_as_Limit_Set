import KacLimitSet2611.KacWeakOrdinaryCoupling

/-! Two independent ordinary couplings yield the two simultaneous signed
prefix estimates through the even and odd coefficient paths. -/
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace KacLimitSet2611

theorem exists_kacSignedPowerPrefixCoupling_of_fractional_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0<γ) (hγ₁ : γ≤1)
    (hMoment : Integrable (fun x : ℝ => |x|^(2+γ)) ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ ρ η : ℝ, 0<η ∧ η≤1/2 ∧
      ∃ μ : Measure (KacBlockPairPath (weakCouplingBlockLength ρ) ×
          KacBlockPairPath (weakCouplingBlockLength ρ)),
        IsProbabilityMeasure μ ∧
        ∃ (X G : KacBlockPairPath (weakCouplingBlockLength ρ) ×
            KacBlockPairPath (weakCouplingBlockLength ρ) → ℕ → ℝ),
          MeasurePreserving X μ (iidCoefficientMeasure ν) ∧
          MeasurePreserving G μ gaussianCoefficientMeasure ∧
          ∀ᵐ ω ∂μ, ∃ C > (0:ℝ), ∀ n : ℕ, ∀ σ : ℝ, |σ|=1 →
            |kacSignedPrefixDifference (X ω) (G ω) σ n| ≤ C*((n:ℝ)+1)^(1/2-η) := by
  obtain ⟨ρ,η,hη,hη₁,μ,hμ,X,G,hX,hG,hErr⟩ := exists_kacOrdinaryPowerPrefixCoupling_of_fractional_moment
    hγ hγ₁ hMoment hmean hsq
  letI : IsProbabilityMeasure μ := hμ
  let Ω := KacBlockPairPath (weakCouplingBlockLength ρ)
  let F (p : Ω × Ω) := interleaveKacCoefficients (X p.1) (X p.2)
  let H (p : Ω × Ω) := interleaveKacCoefficients (G p.1) (G p.2)
  have hF : MeasurePreserving F (μ.prod μ) (iidCoefficientMeasure ν) :=
    (measurePreserving_interleaveKacCoefficients ν).comp (hX.prod hX)
  have hH' := measurePreserving_interleaveKacCoefficients (gaussianReal 0 1)
  rw [iidCoefficientMeasure_gaussian] at hH'
  have hH : MeasurePreserving H (μ.prod μ) gaussianCoefficientMeasure := hH'.comp (hG.prod hG)
  have h₀ := (show MeasurePreserving Prod.fst (μ.prod μ) μ from measurePreserving_fst).quasiMeasurePreserving.ae hErr
  have h₁ := (show MeasurePreserving Prod.snd (μ.prod μ) μ from measurePreserving_snd).quasiMeasurePreserving.ae hErr
  refine ⟨ρ,η,hη,hη₁,μ.prod μ,inferInstance,F,H,hF,hH,?_⟩
  filter_upwards [h₀,h₁] with ω ⟨C,hC,hCω⟩ ⟨D,hD,hDω⟩
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro n σ hσ
  change |kacSignedPrefixDifference (interleaveKacCoefficients (X ω.1) (X ω.2))
    (interleaveKacCoefficients (G ω.1) (G ω.2)) σ n| ≤ _
  rw [kacSignedPrefixDifference_interleave _ _ _ _ hσ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,hσ,one_mul,add_mul]
  have hr (k : ℕ) (hk : k≤n) : ((k:ℝ)+1)^(1/2-η)≤((n:ℝ)+1)^(1/2-η) :=
    Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr hk) 1) (sub_nonneg.mpr hη₁)
  exact add_le_add ((hCω _).trans (mul_le_mul_of_nonneg_left (hr _ (by omega)) hC.le))
    ((hDω _).trans (mul_le_mul_of_nonneg_left (hr _ (by omega)) hD.le))

end KacLimitSet2611

