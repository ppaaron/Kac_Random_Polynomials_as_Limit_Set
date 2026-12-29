import KacFiniteMomentLimitSet.CappedJointSmallJets
import KacFiniteMomentLimitSet.FilteredCommonParameters

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exists_capped_joint_small_jet_parameters
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p ≤ 1)
    (hν : ∀ i z, (P.map (X i)).real (Icc (z - r) (z + r)) ≤ 1 - p) :
    ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧ (1 / 8 : ℝ) + η ≤ 1 / 4 ∧ ε ≤ η / 16 ∧
      8 * η ≤ (1 / 4 : ℝ) - 1 / 8 ∧ 1 ≤ 16 * Real.exp 1 * (1 / 4 : ℝ) / η ∧
      η * Real.log (16 * Real.exp 1 * (1 / 4 : ℝ) / η) + 9 * η ^ 2 / (1 / 8 : ℝ) +
        (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε ≤ 1 / 1024 ∧
      (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε + 25 * ε ^ 2 / (1 / 8 : ℝ) ≤ 1 / 8 ∧
      ∀ L > 0, ∃ T > 0, ∃ H ≥ 8, ∀ (S : Finset (Bool × ℕ)) (h n : Bool × ℕ → ℕ)
        (t : Bool × ℕ → ℝ) (E J : Bool × ℕ → Finset ℕ) (N : ℕ),
        (∀ s, 1 ≤ h s) → (∀ s ∈ S, H ≤ (h s : ℝ)) →
        (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T) →
        (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
        (∀ s ∈ S, ((E s).card : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ)) →
        (∀ s ∈ S, 2 * (J s).card + 8 ≤ ⌊(t s)⁻¹⌋₊) →
        (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n s + 1) →
        (∀ s ∈ S, n s + 1 ≤ 2 ^ N) →
        ∀ z : (s : Bool × ℕ) → Fin ⌊η * (h s : ℝ)⌋₊ → ℝ,
        P.real (⋂ s ∈ S, {ω | ∀ j : Fin ⌊η * (h s : ℝ)⌋₊,
          |linearCoefficientJet (maskedPhaseLinearWeight (shallowSelectedJetWeight η (h s) (t s) (E s))
            (α s.1) (J s)) (Finset.range (n s + 1)) (fun i => X i ω) j - z s j| ≤
              Real.exp (-(1 / 256 : ℝ) * (h s : ℝ))}) ≤ Real.exp (-(L * ∑ s ∈ S, (h s : ℝ))) := by
  obtain ⟨η, ε, hη, _, hSmall, hε, hεη, hGap, hBase, hExponent, hKernelLoss⟩ :=
    exists_filtered_common_parameters (a₁ := 1 / 8) (b := 1 / 4) (ηmax := 1)
      (γ := 1 / 1024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨η, ε, hη, hε, hSmall, hεη, hGap, hBase, hExponent, hKernelLoss, ?_⟩
  intro L hL
  exact admissible_capped_joint_small_jets X hX hInd hB hBound hMean hSecond α hα hr hp hpOne hν
    hη hε hεη hGap hSmall hBase hExponent hKernelLoss hL

end KacFiniteMomentLimitSet
