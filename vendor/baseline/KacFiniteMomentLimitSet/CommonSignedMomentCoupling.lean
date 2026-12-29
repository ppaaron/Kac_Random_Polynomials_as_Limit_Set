import KacFiniteMomentLimitSet.CommonPathCouplings
import KacFiniteMomentLimitSet.FiniteMomentSignedApproximation

set_option autoImplicit false

/-! All scales live over the same actual iid coefficient path. At each
scale both signs use the same complete Gaussian array, retaining its law, revealed-data
independence, filled-pair product law, and uniform complex coupling tail. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

@[reducible]
def CommonSignedFiniteMomentSpace (d : ℕ → ℕ) := (ℕ → ℝ) × ((k : ℕ) → SignedFiniteMomentSpace (d k))

set_option maxHeartbeats 1200000 in
theorem finite_moment_common_path_signed_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ B₀ A : ℝ, 1 ≤ B₀ ∧ 0 < A ∧ ∀ (B : ℕ → ℝ) (d : ℕ → ℕ),
      (∀ k, B₀ ≤ B k) → (∀ k, 0 < d k) → (∀ k, 4 * B k ≤ Real.sqrt (d k : ℝ)) →
      ∃ R : Measure (CommonSignedFiniteMomentSpace d), IsProbabilityMeasure R ∧
        MeasurePreserving Prod.fst R (iidCoefficientMeasure ν) ∧
        ∃ η : ℕ → CommonSignedFiniteMomentSpace d → ℕ → ℝ,
        ∃ G : ℕ → CommonSignedFiniteMomentSpace d → ℤ → ℝ,
          ∀ k,
            MeasurePreserving (η k) R (iidCoefficientMeasure (smallCoefficientLaw ν (B k))) ∧
            MeasurePreserving (G k) R gaussianBilateralMeasure ∧
            IndepFun (fun ω => fun i => revealedCoefficient (B k) (ω.1 i)) (G k) R ∧
            MeasurePreserving (fun ω => fun i => (ω.1 i, η k ω i)) R
              (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν (B k))) ∧
            ∀ (N : ℕ) (u a : ℝ), 0 < u →
              R.real {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n, n + 1 ≤ N ∧ ∃ z : ℂ, 0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧
                2 * complexCouplingErrorBound A ((p - 2) / 512) (B k) u (d k) a <
                  ‖(Complex.cosh z)⁻¹ * ∑ j ∈ Finset.range (n + 1),
                    (((σ ^ j * (η k ω (n - j) - truncationMean ν (B k) - Real.sqrt (truncationVariance ν (B k)) *
                      gaussianForwardCoefficients (G k ω) (n - j)) : ℝ)) : ℂ) * Complex.tanh z ^ j‖} ≤
                12 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
  classical
  obtain ⟨B₀, A, hB₀, hA, hScale⟩ := finite_moment_signed_shared_complex_coupling hp hp₁ hM hMean hSecond
  refine ⟨B₀, A, hB₀, hA, ?_⟩
  intro B d hB hd hSize
  choose Q hQ X Y H hX hY hH hData hPairs hTail using
    (fun k => hScale (B k) (hB k) (d k) (hd k) (hSize k))
  letI (k : ℕ) : IsProbabilityMeasure (Q k) := hQ k
  letI (k : ℕ) : StandardBorelSpace (SignedFiniteMomentSpace (d k)) := by
    letI : StandardBorelSpace (Fin (d k) → ℝ) := StandardBorelSpace.pi_countable
    letI : StandardBorelSpace (CouplingBlockSpace (d k)) := StandardBorelSpace.prod
    letI : StandardBorelSpace (ℕ → CouplingBlockSpace (d k)) := StandardBorelSpace.pi_countable
    letI : StandardBorelSpace (ℕ → ℝ) := StandardBorelSpace.pi_countable
    letI : StandardBorelSpace ((ℕ → CouplingBlockSpace (d k)) × (ℕ → ℝ)) := StandardBorelSpace.prod
    letI : StandardBorelSpace (SharedGaussianArraySpace (d k)) := StandardBorelSpace.prod
    letI : StandardBorelSpace (SharedGaussianArraySpace (d k) × SharedGaussianArraySpace (d k)) := StandardBorelSpace.prod
    letI : StandardBorelSpace ((SharedGaussianArraySpace (d k) × SharedGaussianArraySpace (d k)) × (ℕ → ℝ)) := StandardBorelSpace.prod
    exact StandardBorelSpace.prod
  obtain ⟨R, hR, hOriginal, hW, hMatch⟩ := exists_countable_extension_with_common_statistic
    (iidCoefficientMeasure ν) Q X hX
  letI : IsProbabilityMeasure R := hR
  let η (k : ℕ) (ω : CommonSignedFiniteMomentSpace d) := Y k (ω.2 k)
  let G (k : ℕ) (ω : CommonSignedFiniteMomentSpace d) := H k (ω.2 k)
  have hEta (k : ℕ) : MeasurePreserving (η k) R (iidCoefficientMeasure (smallCoefficientLaw ν (B k))) :=
    (hY k).comp (hW k)
  have hGauss (k : ℕ) : MeasurePreserving (G k) R gaussianBilateralMeasure := (hH k).comp (hW k)
  refine ⟨R, hR, hOriginal, η, G, ?_⟩
  intro k
  have hRevealed : Measurable (fun x : ℕ → ℝ => fun i => revealedCoefficient (B k) (x i)) :=
    measurable_pi_lambda _ (fun i => (revealedCoefficient_measurable (B k)).comp (measurable_pi_apply i))
  have hIndependent : IndepFun (fun ω : CommonSignedFiniteMomentSpace d => fun i => revealedCoefficient (B k) (ω.1 i)) (G k) R :=
    common_statistic_independence (hW k) (hX k).measurable (hMatch.mono (fun ω hω => hω k))
      hRevealed (hH k).measurable (hData k)
  have hPairLaw : MeasurePreserving (fun ω : CommonSignedFiniteMomentSpace d => fun i => (ω.1 i, η k ω i)) R
      (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν (B k))) := by
    refine ⟨measurable_pi_lambda _ (fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (hEta k).measurable)), ?_⟩
    calc
      _ = R.map (fun ω : CommonSignedFiniteMomentSpace d => fun i => (X k (ω.2 k) i, η k ω i)) := by
        apply Measure.map_congr
        filter_upwards [hMatch] with ω hω
        funext i
        rw [hω k]
      _ = _ := ((hPairs k).comp (hW k)).map_eq
  refine ⟨hEta k, hGauss k, hIndependent, hPairLaw, ?_⟩
  intro N u a hu
  have h := hTail k N u a hu
  apply le_trans ?_ h
  let E : Set (SignedFiniteMomentSpace (d k)) := {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n, n + 1 ≤ N ∧ ∃ z : ℂ,
    0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧
      2 * complexCouplingErrorBound A ((p - 2) / 512) (B k) u (d k) a <
        ‖(Complex.cosh z)⁻¹ * ∑ j ∈ Finset.range (n + 1),
          (((σ ^ j * (Y k ω (n - j) - truncationMean ν (B k) - Real.sqrt (truncationVariance ν (B k)) *
            gaussianForwardCoefficients (H k ω) (n - j)) : ℝ)) : ℂ) * Complex.tanh z ^ j‖}
  simpa only [E, η, G, Set.preimage_setOf_eq] using measureReal_preimage_le_of_preserving (hW k) E

end KacFiniteMomentLimitSet
