import KacFiniteMomentLimitSet.UniformHighBlockRate
import KacFiniteMomentLimitSet.FiniteBlockCircleEvents
import KacFiniteMomentLimitSet.FiniteBlockUnionJointBound
import KacFiniteMomentLimitSet.BlockLabelWeightSum
import KacFiniteMomentLimitSet.FilteredHighCircleDyadicDecomposition
import KacFiniteMomentLimitSet.UnitPhaseCoefficients

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2400000 in
theorem uniform_finite_filtered_high_joint_envelope
    {Ω : Type*} [MeasurableSpace Ω] {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B * Real.sqrt ((i : ℝ) + 1))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) = 0) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ 2)
    (α : Bool → ℕ → ℝ) (hα : ∀ s i, |α s i| = 1),
      ∀ (S : Finset (Bool × ℕ)) (N : ℕ) (h d : S → ℕ) (q : ∀ r : S, Fin (d r) → ℕ)
        (E F D : S → Finset ℕ) (t R ℓ : S → ℝ),
        (∀ r, H ≤ (h r : ℝ)) →
        (∀ r, 2 * (B + 2) ≤ Real.exp ((1 / 64 : ℝ) * (h r : ℝ))) → (∀ r, d r ≤ h r) →
        (∀ r, D r ⊆ Finset.range (2 ^ N)) →
        (∀ r, 0 < t r) → (∀ r, t r ≤ 1 / 8) → (∀ r, 0 < R r) → (∀ r, 0 < ℓ r) →
        (∀ r, 1 / 2 ≤ t r * ℓ r) → (∀ r, (E r).card / (R r) ≤ t r / 8) →
        (∀ r j, 0 < q r j) → (∀ r j, 2 * q r j ≤ h r) →
        (∀ r j, 0 < filteredLogDerivativeScale (finiteExponentFilter (E r)) (F r) (t r) (q r j)) →
        (∀ r j, Real.sqrt (ℓ r) * filterAmplitudeScale (E r) (R r) * kacLogDerivativePeak (q r j) ≤
          (t r) ^ (q r j) * filteredLogDerivativeScale (finiteExponentFilter (E r)) (F r) (t r) (q r j) *
            Real.exp ((1 / 8 : ℝ) * (h r : ℝ))) →
        (∀ r, 1 ≤ t r * (2 : ℝ) ^ r.val.2) → (∀ r, t r * (2 : ℝ) ^ r.val.2 ≤ 2) →
        P.real (⋂ r : S, {ω | ∃ j : Fin (d r), Real.exp (-(1 / 128 : ℝ) * (h r : ℝ)) ≤
          filteredHighCircleEnvelope (phaseCoefficientArray X (α r.val.1)) (E r) (F r) (D r) (t r) (h r) (q r j) ω}) ≤
          Real.exp (-(Λ * ∑ r : S, (h r : ℝ))) := by
  classical
  let A := 2 * Λ + 1
  let b := Real.log 2 / 64
  have hA : 0 < A := by dsimp only [A]; positivity
  have hb : 0 < b := by dsimp only [b]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨Hblock, hHblock, hBlockRates⟩ := uniform_filtered_high_block_circle_arbitrary_rate (Ω := Ω) hA
  let Hs (_ : Bool) := Hblock
  obtain ⟨Hlabel, hHlabel, hLabel⟩ := eventually_block_label_weight_sum hA (show Λ < A by dsimp only [A]; linarith only [hΛ])
  let H := max Hlabel (max (Hs false) (Hs true))
  have hH : 1 ≤ H := hHlabel.trans (le_max_left _ _)
  have hHsBound (s : Bool) : Hs s ≤ H := by
    cases s
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H, hH, ?_⟩
  intro P hP X hX hInd B hB hBound hMean hSecond α hα S N h d q E F D t R ℓ hLarge hCap hDim hCover ht htSmall hR hℓ hStep hSlope hq hqh hS hScale hLo hHi
  let Y (s : Bool) := phaseCoefficientArray X (α s)
  have hRates (s : Bool) := hBlockRates P (Y s)
    (phaseCoefficientArray_measurable X hX (α s)) (phaseCoefficientArray_independent X hInd (α s)) hB
    (fun i => (hBound i).mono (fun ω hω => by
      change |phaseCoefficientArray X (α s) i ω| ≤ _
      rw [phaseCoefficientArray_abs X (α s) (hα s) i ω]
      exact hω))
    (phaseCoefficientArray_mean_zero X hMean (α s))
    (fun i => by rw [phaseCoefficientArray_second_moment X (α s) (hα s) i]; exact hSecond i)

  let C (r : S) (j : Fin (d r)) (k : ℕ) : Set (physicalDyadicBlock k → ℝ) :=
    filteredFiniteBlockCircleEvent (α r.val.1) (E r) (F r) (D r ∩ physicalDyadicBlock k) (physicalDyadicBlock k)
      (t r) (h r) (q r j) (geometricBlockWeight b r.val.2 k * Real.exp (-(1 / 128 : ℝ) * (h r : ℝ)))
  have hC (r : S) (j : Fin (d r)) (k : ℕ) : MeasurableSet (C r j k) :=
    filteredFiniteBlockCircleEvent_measurable _ _ _ _ _ _ _ _ _
  have hTail (r : S) (j : Fin (d r)) (k : Fin N) :
      P.real ((fun ω (i : physicalDyadicBlock k) => X i ω) ⁻¹' C r j k) ≤
        Real.exp (-(A * (((h r : ℝ) + 1 + |(k.val : ℝ) - (r.val.2 : ℝ)|) /
          geometricBlockWeight b r.val.2 k))) := by
    dsimp only [C]
    rw [filteredFiniteBlockCircleEvent_preimage X (α r.val.1) (E r) (F r)
      (D r ∩ physicalDyadicBlock k) (physicalDyadicBlock k)
      (fun i hi => (Finset.mem_inter.mp hi).2)]
    have hRate := hRates r.val.1 (E r) (F r) (D r ∩ physicalDyadicBlock k)
      (t r) (R r) (ℓ r) (1 / 8) (h r) (q r j) r.val.2 k
      (ht r) (htSmall r) (hR r) (hℓ r) (hStep r) ((hHsBound r.val.1).trans (hLarge r)) (hCap r)
      (hq r j) (hqh r j) (hS r j) (hSlope r) (le_refl (1 / 8 : ℝ)) (hScale r j) (hLo r) (hHi r)
      (fun i hi => (Finset.mem_inter.mp hi).2)
    simpa only [Y, phaseCoefficientArray] using hRate
  have hWeight (r : S) : (∑ v : Fin (d r) × Fin N,
      Real.exp (-(A * ((h r : ℝ) + 1 + |(v.2.val : ℝ) - (r.val.2 : ℝ)|)))) ≤ Real.exp (-(Λ * (h r : ℝ))) :=
    hLabel (h r : ℝ) (d r) N r.val.2 ((le_max_left _ _).trans (hLarge r)) (Nat.cast_le.mpr (hDim r))
  have hUnion := finite_block_union_joint_bound X hInd hX S (fun r => (h r : ℝ)) d N hb hA.le
    (fun r => Nat.cast_nonneg (h r)) C hC hTail hWeight
  apply le_trans (measureReal_mono ?_) hUnion
  intro ω hω
  apply Set.mem_iInter.mpr
  intro r
  obtain ⟨j, hj⟩ := Set.mem_iInter.mp hω r
  have hh : 0 < h r := Nat.cast_pos.mp (zero_lt_one.trans_le (hH.trans (hLarge r)))
  have hBlock := filtered_high_circle_bad_subset_blocks (Y r.val.1) (E r) (F r) (D r) (ht r) hb
    (Real.exp_pos (-(1 / 128 : ℝ) * (h r : ℝ))) hh (q r j) N r.val.2 (hCover r) hj
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hBlock
  apply Set.mem_iUnion.mpr
  refine ⟨(j, k), ?_⟩
  dsimp only [C]
  rw [filteredFiniteBlockCircleEvent_preimage X (α r.val.1) (E r) (F r)
    (D r ∩ physicalDyadicBlock k) (physicalDyadicBlock k)
    (fun i hi => (Finset.mem_inter.mp hi).2)]
  exact hk

end KacFiniteMomentLimitSet
