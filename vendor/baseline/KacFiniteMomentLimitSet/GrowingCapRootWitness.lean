import KacFiniteMomentLimitSet.CappedJointRootWitness
import KacFiniteMomentLimitSet.EliminatedHoleJointJets
import KacFiniteMomentLimitSet.UniformHighJointEnvelope
import KacFiniteMomentLimitSet.FilteredRootAlternative
import KacFiniteMomentLimitSet.AdmissibleShallowRowGeometry
import KacFiniteMomentLimitSet.TwoFamilyJointUnion
import KacFiniteMomentLimitSet.FiniteSubtypeValues

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem growing_cap_eliminated_hole_root_witness_bound
    {Ω : Type*} [MeasurableSpace Ω]
    {r p η ε : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p ≤ 1)
    (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 16)
    (hGap : 8 * η ≤ (1 / 4 : ℝ) - 1 / 8) (hSmall : (1 / 8 : ℝ) + η ≤ 1 / 4)
    (hBase : 1 ≤ 16 * Real.exp 1 * (1 / 4 : ℝ) / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * (1 / 4 : ℝ) / η) + 9 * η ^ 2 / (1 / 8 : ℝ) +
      (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε ≤ 1 / 1024)
    (hKernelLoss : (Real.log (1 + 4 * (1 / 4 : ℝ)) + 1) * ε + 25 * ε ^ 2 / (1 / 8 : ℝ) ≤ 1 / 8)
    {L : ℝ} (hL : 0 < L) :
    ∃ T > 0, ∃ H ≥ 512, ∀ (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (hν : ∀ i z, (P.map (X i)).real (Icc (z - r) (z + r)) ≤ 1 - p),
      ∀ (S : Finset (Bool × ℕ)) (h n : Bool × ℕ → ℕ)
      (t : Bool × ℕ → ℝ) (E J : Bool × ℕ → Finset ℕ) (a m : Bool × ℕ → ℕ → ℝ) (N : ℕ),
      (∀ s, 1 ≤ h s) → (∀ s ∈ S, H ≤ (h s : ℝ)) →
      (∀ s ∈ S, 2 * (B + 2) ≤ Real.exp ((1 / 64 : ℝ) * (h s : ℝ))) →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, ((E s).card : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ)) →
      (∀ s ∈ S, 8 ≤ ⌊(t s)⁻¹⌋₊) → (∀ s ∈ S, J s ⊆ E s) →
      (∀ s ∈ S, J s ⊆ Finset.range (n s + 1)) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n s + 1) →
      (∀ s ∈ S, n s + 1 ≤ 2 ^ N) →
      (∀ s ∈ S, ∀ (j : Fin ⌊η * (h s : ℝ)⌋₊) (x : ℝ), x ∈ Icc (t s) (t s + t s / 1024) →
        ‖(∑ i ∈ Finset.range (n s + 1) \ J s, (α s.1 i * m s i) •
            filteredHighDerivativeKernel (E s) (kacOriginJetSupport (t s) (1 / 32) (1 / 4) (h s : ℝ))
              (t s) (h s) (⌈(1 / 8 : ℝ) * (h s : ℝ)⌉₊ + j.val) i (x : ℂ)) +
          (∑ i ∈ J s, (α s.1 i * a s i) •
            filteredHighDerivativeKernel (E s) (kacOriginJetSupport (t s) (1 / 32) (1 / 4) (h s : ℝ))
              (t s) (h s) (⌈(1 / 8 : ℝ) * (h s : ℝ)⌉₊ + j.val) i (x : ℂ))‖ ≤
            2 * Real.exp (-(h s : ℝ) / 32)) →
      P.real (⋂ s ∈ S, shallowFilledRootWitnessEvent X (α s.1) (a s) (m s) (J s) (n s) (h s) (t s)) ≤
        Real.exp (-(L * ∑ s ∈ S, (h s : ℝ))) := by
  classical
  let A := 2 * L
  have hA : 0 < A := by dsimp only [A]; positivity
  have hTwoA : 0 < 2 * A := by positivity
  obtain ⟨Tsmall, hTsmall, Ksmall, hKsmall, hSmallUniform⟩ := uniform_capped_joint_small_jets_with_eliminated_holes (Ω := Ω)
    hr hp hpOne hη hε hεη hGap hSmall hBase hExponent hKernelLoss hTwoA
  obtain ⟨Khigh, hKhigh, hHighUniform⟩ := uniform_finite_filtered_high_joint_envelope (Ω := Ω) hTwoA
  let T := min (1 / 8 : ℝ) Tsmall
  let H := 512 + 8 / η + 3 / ε + Ksmall + Khigh + 1 / L
  have hT : 0 < T := lt_min (by norm_num) hTsmall
  have hDivη : 0 < 8 / η := by positivity
  have hDivε : 0 < 3 / ε := by positivity
  have hDivL : 0 < 1 / L := by positivity
  have hH : 512 ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hDivL, hKsmall, hKhigh]
  have hHKsmall : Ksmall ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hDivL, hKsmall, hKhigh]
  have hHKhigh : Khigh ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hDivL, hKsmall, hKhigh]
  have hHη : 8 / η ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hDivL, hKsmall, hKhigh]
  have hHε : 3 / ε ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hDivL, hKsmall, hKhigh]
  have hHL : 1 / L ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hDivL, hKsmall, hKhigh]
  refine ⟨T, hT, H, hH, ?_⟩
  intro P hP X hX hInd B hB hBound hMean hSecond α hα hν S h n t E J a m N hh hLarge hCap ht htT hDyadic hLoss hHoles hJE hJD hCut hCover hRemainder
  have hSmallRate := hSmallUniform P X hX hInd hB hBound hMean hSecond α hα hν
  have hHighRate := hHighUniform P X hX hInd hB hBound hMean hSecond α hα
  have hCapSmall (s : Bool × ℕ) (hs : s ∈ S) : B + 2 ≤ Real.exp ((1 / 64 : ℝ) * (h s : ℝ)) := by
    have h := hCap s hs
    linarith only [h, hB]
  let d (s : Bool × ℕ) := ⌊η * (h s : ℝ)⌋₊
  let q (s : Bool × ℕ) (j : Fin (d s)) := ⌈(1 / 8 : ℝ) * (h s : ℝ)⌉₊ + j.val
  let F (s : Bool × ℕ) := kacOriginJetSupport (t s) (1 / 32) (1 / 4) (h s : ℝ)
  let D (s : Bool × ℕ) := Finset.range (n s + 1) \ J s
  let R (s : Bool × ℕ) := (1 / 4 : ℝ) * (h s : ℝ) / t s
  let ℓ (s : Bool × ℕ) := (⌊(t s)⁻¹⌋₊ : ℝ)
  let z (s : Bool × ℕ) (j : Fin (d s)) := -linearCoefficientJet (shallowSelectedJetWeight η (h s) (t s) (E s))
    (Finset.range (n s + 1)) (fun i => α s.1 i * deterministicRevealedMeanCoefficient (J s) (a s) (m s) i) j
  let Small (s : Bool × ℕ) := {ω | ∀ j : Fin (d s),
    |linearCoefficientJet (maskedPhaseLinearWeight (shallowSelectedJetWeight η (h s) (t s) (E s))
      (α s.1) (J s)) (Finset.range (n s + 1)) (fun i => X i ω) j - z s j| ≤ Real.exp (-(h s : ℝ) / 256)}
  let High (s : Bool × ℕ) := {ω | ∃ j : Fin (d s), Real.exp (-(h s : ℝ) / 128) ≤
    filteredHighCircleEnvelope (phaseCoefficientArray X (α s.1)) (E s) (F s) (D s) (t s) (h s) (q s j) ω}
  have hGeometry (s : Bool × ℕ) (hs : s ∈ S) := admissible_shallow_row_geometry
    (ht s hs) ((htT s hs).trans (min_le_left _ _)) hη hε hεη hGap hSmall hKernelLoss
    (show 8 ≤ h s by exact_mod_cast (show (8 : ℝ) ≤ (h s : ℝ) by linarith only [hH, hLarge s hs]))
    (show 8 ≤ η * (h s : ℝ) by
      have hq := (div_le_iff₀ hη).mp (hHη.trans (hLarge s hs)); nlinarith only [hq])
    (show 3 ≤ ε * (h s : ℝ) by
      have hq := (div_le_iff₀ hε).mp (hHε.trans (hLarge s hs)); nlinarith only [hq])
    (E s) (hLoss s hs)
  choose hDimPos hDimBound hCard hRpos hℓpos hStep hSlope hJets using hGeometry
  have hSmallFamily (W : Finset S) : P.real (⋂ s ∈ W, Small s) ≤
      Real.exp (-(2 * A * ∑ s ∈ W, (h s : ℝ))) := by
    let V := finiteSubtypeValues S W
    have hVS := finiteSubtypeValues_subset S W
    have hb := hSmallRate V h n t E J N hh (fun s hs => hHKsmall.trans (hLarge s (hVS hs)))
      (fun s hs => hCapSmall s (hVS hs)) (fun s hs => ht s (hVS hs)) (fun s hs => (htT s (hVS hs)).trans (min_le_right _ _))
      (fun s hs => hDyadic s (hVS hs)) (fun s hs => hLoss s (hVS hs)) (fun s hs => hHoles s (hVS hs)) (fun s hs => hJE s (hVS hs))
      (fun s hs => hCut s (hVS hs)) (fun s hs => hCover s (hVS hs)) z
    have hExp (v : ℝ) : -(1 / 256 : ℝ) * v = -v / 256 := by ring
    simp only [hExp] at hb
    change P.real (⋂ s ∈ V, Small s) ≤ _ at hb
    rw [iInter_finiteSubtypeValues S W Small]
    rw [show (∑ s ∈ V, (h s : ℝ)) = ∑ s ∈ W, (h s : ℝ) from
      sum_finiteSubtypeValues S W (fun s => (h s : ℝ))] at hb
    exact hb
  have hHighFamily (W : Finset S) : P.real (⋂ s ∈ W, High s) ≤
      Real.exp (-(2 * A * ∑ s ∈ W, (h s : ℝ))) := by
    let V := finiteSubtypeValues S W
    have hVS := finiteSubtypeValues_subset S W
    have hb := hHighRate V N (fun s => h s) (fun s => d s) (fun s => q s)
      (fun s => E s) (fun s => F s) (fun s => D s) (fun s => t s) (fun s => R s) (fun s => ℓ s)
      (fun s => hHKhigh.trans (hLarge s (hVS s.property)))
      (fun s => hCap s (hVS s.property)) (fun s => hDimBound s (hVS s.property))
      (fun s i hi => Finset.mem_range.mpr ((Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1).trans_le (hCover s (hVS s.property))))
      (fun s => ht s (hVS s.property)) (fun s => (htT s (hVS s.property)).trans (min_le_left _ _))
      (fun s => hRpos s (hVS s.property)) (fun s => hℓpos s (hVS s.property))
      (fun s => hStep s (hVS s.property)) (fun s => hSlope s (hVS s.property))
      (fun s j => (hJets s (hVS s.property) j).1) (fun s j => (hJets s (hVS s.property) j).2.1)
      (fun s j => (hJets s (hVS s.property) j).2.2.1)
      (fun s j => by simpa only [ℓ, R, q, F, one_div_mul_eq_div] using (hJets s (hVS s.property) j).2.2.2)
      (fun s => (hDyadic s (hVS s.property)).1) (fun s => (hDyadic s (hVS s.property)).2)
    have hExp (v : ℝ) : -(1 / 128 : ℝ) * v = -v / 128 := by ring
    simp only [hExp] at hb
    change P.real (⋂ s : V, High s) ≤ _ at hb
    rw [iInter_finset_subtype V High, Finset.sum_coe_sort V (fun s => (h s : ℝ))] at hb
    rw [iInter_finiteSubtypeValues S W High]
    rw [show (∑ s ∈ V, (h s : ℝ)) = ∑ s ∈ W, (h s : ℝ) from
      sum_finiteSubtypeValues S W (fun s => (h s : ℝ))] at hb
    exact hb
  have hUnion := measureReal_two_family_joint_union_le_exp (fun s : S => Small s) (fun s : S => High s)
    (fun s => (h s : ℝ)) hA.le hSmallFamily hHighFamily (fun s => by
      apply two_exp_rate_absorb
      have hv := (div_le_iff₀ hL).mp (hHL.trans (hLarge s s.property))
      nlinarith only [hv])
  have hSub : (⋂ s ∈ S, shallowFilledRootWitnessEvent X (α s.1) (a s) (m s) (J s) (n s) (h s) (t s)) ⊆
      ⋂ s : S, Small s ∪ High s := by
    intro ω hω
    apply Set.mem_iInter.mpr
    intro s
    obtain ⟨u, hu, hUI, hUZero⟩ := Set.mem_iInter.mp (Set.mem_iInter.mp hω s) s.property
    have hAlt := filtered_root_witness_small_jet_or_high_envelope (E s) (F s) (J s) (n s) (h s)
      ⌈(1 / 8 : ℝ) * (h s : ℝ)⌉₊ (d s) (ht s s.property) (hH.trans (hLarge s s.property))
      (hCard s s.property) (hJD s s.property) (α s.val.1) (a s) (m s) (fun i => X i ω)
      (fun j => by have hq := (hJets s s.property j).2.1; omega)
      (fun j => (hJets s s.property j).2.2.1) hu hUI hUZero (hRemainder s s.property)
    simpa only [Small, High, z, shallowSelectedJetWeight, phaseCoefficientArray, F, D, q, d] using hAlt
  refine (measureReal_mono hSub).trans (hUnion.trans_eq ?_)
  rw [Finset.sum_coe_sort S (fun s => (h s : ℝ))]

end KacFiniteMomentLimitSet
