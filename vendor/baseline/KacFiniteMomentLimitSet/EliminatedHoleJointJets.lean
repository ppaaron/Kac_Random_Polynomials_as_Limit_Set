import KacFiniteMomentLimitSet.GrowingCapJointSmallJets
import KacFiniteMomentLimitSet.EliminatedHoleWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem uniform_capped_joint_small_jets_with_eliminated_holes
    {Ω : Type*} [MeasurableSpace Ω]
    {r p η ε : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p ≤ 1)
    (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 16)
    (hGap : 8 * η ≤ (1 / 4 : ℝ) - 1 / 8) (hSmall : (1 / 8 : ℝ) + η ≤ 1 / 4)
    (hBase : 1 ≤ 16 * Real.exp 1 * (1 / 4 : ℝ) / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * (1 / 4 : ℝ) / η) + 9 * η ^ 2 / (1 / 8 : ℝ) +
      (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε ≤ 1 / 1024)
    (hKernelLoss : (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε + 25 * ε ^ 2 / (1 / 8 : ℝ) ≤ 1 / 8)
    {L : ℝ} (hL : 0 < L) :
    ∃ T > 0, ∃ H ≥ 8, ∀ (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (hν : ∀ i z, (P.map (X i)).real (Icc (z - r) (z + r)) ≤ 1 - p),
      ∀ (S : Finset (Bool × ℕ)) (h n : Bool × ℕ → ℕ)
      (t : Bool × ℕ → ℝ) (E J : Bool × ℕ → Finset ℕ) (N : ℕ),
      (∀ s, 1 ≤ h s) → (∀ s ∈ S, H ≤ (h s : ℝ)) →
      (∀ s ∈ S, B + 2 ≤ Real.exp ((1 / 64 : ℝ) * (h s : ℝ))) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, ((E s).card : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ)) →
      (∀ s ∈ S, 8 ≤ ⌊(t s)⁻¹⌋₊) → (∀ s ∈ S, J s ⊆ E s) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n s + 1) →
      (∀ s ∈ S, n s + 1 ≤ 2 ^ N) →
      ∀ z : (s : Bool × ℕ) → Fin ⌊η * (h s : ℝ)⌋₊ → ℝ,
      P.real (⋂ s ∈ S, {ω | ∀ j : Fin ⌊η * (h s : ℝ)⌋₊,
        |linearCoefficientJet (maskedPhaseLinearWeight (shallowSelectedJetWeight η (h s) (t s) (E s))
          (α s.1) (J s)) (Finset.range (n s + 1)) (fun i => X i ω) j - z s j| ≤
            Real.exp (-(1 / 256 : ℝ) * (h s : ℝ))}) ≤ Real.exp (-(L * ∑ s ∈ S, (h s : ℝ))) := by
  classical
  obtain ⟨T, hT, H, hH, hUniform⟩ := uniform_admissible_capped_joint_small_jets (Ω := Ω)
    hr hp hpOne hη hε hεη hGap hSmall hBase hExponent hKernelLoss hL
  refine ⟨T, hT, H, hH, ?_⟩
  intro P hP X hX hInd B hB hBound hMean hSecond α hα hν S h n t E J N hh hLarge hCap ht htT hDyadic hLoss hHoles hJE hCut hCover z
  have hBound := hUniform P X hX hInd hB hBound hMean hSecond α hα hν
    S h n t E (fun _ => ∅) N hh hLarge hCap ht htT hDyadic hLoss
    (fun s hs => by simpa only [Finset.card_empty, mul_zero, zero_add] using hHoles s hs) hCut hCover z
  refine (measureReal_mono ?_).trans hBound
  intro ω hω
  apply Set.mem_iInter.mpr
  intro s
  apply Set.mem_iInter.mpr
  intro hs
  have hRow := Set.mem_iInter.mp (Set.mem_iInter.mp hω s) hs
  rwa [masked_shallow_jet_eliminated_holes (E s) (J s) (hJE s hs) η (h s) (t s) (α s.1)] at hRow

end KacFiniteMomentLimitSet
