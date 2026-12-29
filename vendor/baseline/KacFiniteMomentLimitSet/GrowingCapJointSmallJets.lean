import KacFiniteMomentLimitSet.CappedJointSmallJets
import KacFiniteMomentLimitSet.DisjointWindowFullJets
import KacFiniteMomentLimitSet.UniformMaskedJetRate
import KacFiniteMomentLimitSet.MaskedPhaseWeightBounds
import KacFiniteMomentLimitSet.UniformLowBlockRate
import KacFiniteMomentLimitSet.AdmissibleSelectedNormalization
import KacFiniteMomentLimitSet.SmallJetTolerance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem uniform_admissible_capped_joint_small_jets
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
      (∀ s ∈ S, 2 * (J s).card + 8 ≤ ⌊(t s)⁻¹⌋₊) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n s + 1) →
      (∀ s ∈ S, n s + 1 ≤ 2 ^ N) →
      ∀ z : (s : Bool × ℕ) → Fin ⌊η * (h s : ℝ)⌋₊ → ℝ,
      P.real (⋂ s ∈ S, {ω | ∀ j : Fin ⌊η * (h s : ℝ)⌋₊,
        |linearCoefficientJet (maskedPhaseLinearWeight (shallowSelectedJetWeight η (h s) (t s) (E s))
          (α s.1) (J s)) (Finset.range (n s + 1)) (fun i => X i ω) j - z s j| ≤
            Real.exp (-(1 / 256 : ℝ) * (h s : ℝ))}) ≤ Real.exp (-(L * ∑ s ∈ S, (h s : ℝ))) := by
  classical
  let Λ := 46 * L
  let A := 2 * Λ
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hTwoA : 0 < 2 * A := by positivity
  obtain ⟨Tfresh, hTfresh, Kfresh, hKfresh, hFreshRate⟩ :=
    uniform_admissible_filtered_masked_phase_jet_exponential_rate (Ω := Ω)
      hr hp hpOne (a := 1 / 32) (a₁ := 1 / 8) (b := 1 / 4)
      (γ := 1 / 512) (by norm_num) (by norm_num) (by norm_num) hη (by norm_num)
      hεη hGap hBase (by convert hExponent using 1 <;> norm_num) hTwoA
  let T (_ : Bool) := Tfresh
  have hT (_ : Bool) : 0 < Tfresh := hTfresh
  let K (_ : Bool) := Kfresh
  have hK (_ : Bool) : 1 ≤ Kfresh := hKfresh
  obtain ⟨Ktail, hKtail, hTailUniform⟩ := uniform_filtered_low_upper_block_arbitrary_rate (Ω := Ω) hTwoA
  obtain ⟨Kweight, hKweight, hWeight⟩ := eventually_prefix_block_label_weight_sum hΛ
    (show Λ < A by dsimp only [A]; linarith only [hΛ])
  let T₀ := min (1 / 8 : ℝ) (min (T false) (T true))
  have hT₀ : 0 < T₀ := lt_min (by norm_num) (lt_min (hT false) (hT true))
  have hT₀Small : T₀ ≤ 1 / 8 := min_le_left _ _
  have hTσ (σ : Bool) : T₀ ≤ T σ := by
    cases σ
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let H := 512 + 8 / η + 3 / ε + K false + K true + Ktail + Kweight
  have hDivη : 0 < 8 / η := by positivity
  have hDivε : 0 < 3 / ε := by positivity
  have hH : 512 ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hK false, hK true, hKtail, hKweight]
  have hHK (σ : Bool) : K σ ≤ H := by
    cases σ <;> dsimp only [H] <;> linarith only [hDivη, hDivε, hK false, hK true, hKtail, hKweight]
  have hHTail : Ktail ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hK false, hK true, hKtail, hKweight]
  have hHWeight : Kweight ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hK false, hK true, hKtail, hKweight]
  have hHη : 8 / η ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hK false, hK true, hKtail, hKweight]
  have hHε : 3 / ε ≤ H := by dsimp only [H]; linarith only [hDivη, hDivε, hK false, hK true, hKtail, hKweight]
  refine ⟨T₀, hT₀, H, by linarith only [hH], ?_⟩
  intro P hP X hX hInd B hB hBound hMean hSecond α hα hν S h n t E J N hh hLarge hCap ht htT hDyadic hLoss hHoles hCut hCover z
  have hRate (σ : Bool) := hFreshRate P X hInd hX (α σ) (hα σ) hν
  have hTail := hTailUniform P X hX hInd hB hBound hMean hSecond
  let w (s : Bool × ℕ) := (h s : ℝ)
  let d (s : Bool × ℕ) := ⌊η * (h s : ℝ)⌋₊
  let b (s : Bool × ℕ) := maskedPhaseLinearWeight (shallowSelectedJetWeight η (h s) (t s) (E s)) (α s.1) (J s)
  have hw (s : Bool × ℕ) : 0 < w s := by
    dsimp only [w]
    exact_mod_cast (show 0 < h s by have hhs := hh s; omega)
  have hηOne : η ≤ 1 := by linarith only [hSmall]
  have hOrderData (s : Bool × ℕ) (hs : s ∈ S) (j : Fin (d s)) :=
    admissible_selected_derivative_normalization (ht s hs) ((htT s hs).trans hT₀Small)
      (a := 1 / 32) (a₁ := 1 / 8) (b := 1 / 4) (by norm_num) (by norm_num) hη hε hεη hGap hSmall hKernelLoss
      (show 8 ≤ h s by exact_mod_cast (show (8 : ℝ) ≤ (h s : ℝ) by linarith only [hH, hLarge s hs]))
      (show 8 ≤ η * (h s : ℝ) by
        have hq := (div_le_iff₀ hη).mp (hHη.trans (hLarge s hs)); nlinarith only [hq])
      (show 3 ≤ ε * (h s : ℝ) by
        have hq := (div_le_iff₀ hε).mp (hHε.trans (hLarge s hs)); nlinarith only [hq])
      (E s) (hLoss s hs) j
  obtain ⟨U, hUS, hU, hMass⟩ := exists_signed_dyadic_disjoint_windows S w hw
  have hFreshU (s : Bool × ℕ) (hs : s ∈ U) (a : Fin (d s) → ℝ) :
      P.real {ω | ∀ j, |linearCoefficientJet (b s)
        (Finset.Ico ⌈(1 / 64 : ℝ) * (2 : ℝ) ^ s.2 * w s⌉₊ ⌈16 * (2 : ℝ) ^ s.2 * w s⌉₊)
        (fun i => X i ω) j - a j| ≤ Real.exp (-(1 / 512 : ℝ) * w s)} ≤ Real.exp (-(2 * A * w s)) := by
    have hsS := hUS hs
    have hSupport := kacOriginJetSupport_subset_fixed_dyadic_window (ht s hsS) (hw s).le s.2
      (hDyadic s hsS).1 (hDyadic s hsS).2
    have hSupportJ : kacOriginJetSupport (t s) (1 / 32) (1 / 4) (w s) \ J s ⊆
        Finset.Ico ⌈(1 / 64 : ℝ) * (2 : ℝ) ^ s.2 * w s⌉₊ ⌈16 * (2 : ℝ) ^ s.2 * w s⌉₊ :=
      Finset.sdiff_subset.trans hSupport
    simpa only [b, shallowSelectedJetWeight, w, d, mul_assoc] using
      hRate s.1 (t s) (w s) (ht s hsS) ((htT s hsS).trans (hTσ s.1))
        ((hHK s.1).trans (hLarge s hsS)) (E s) (J s) _ (hLoss s hsS) (hHoles s hsS) hSupportJ a
  have hTailU (s : Bool × ℕ) (hs : s ∈ U) (j : Fin (d s)) (k : Fin N) :
      P.real {ω | geometricBlockWeight (1 / 256) s.2 k * Real.exp (-(1 / 512 : ℝ) * w s) ≤
        |linearCoefficientJet (b s) (Finset.Ico ⌈16 * (2 : ℝ) ^ s.2 * w s⌉₊ (n s + 1) ∩ physicalDyadicBlock k)
          (fun i => X i ω) j|} ≤
        Real.exp (-((2 * A) * ((w s + 1 + |(k.val : ℝ) - (s.2 : ℝ)|) / geometricBlockWeight (1 / 256) s.2 k))) := by
    have hsS := hUS hs
    obtain ⟨hR, hℓ, hStep, hq, hqh, hScalePos, hSlope, hPeak⟩ := hOrderData s hsS j
    have hDom (i : ℕ) : |b s j i| ≤ |filteredNormalizedDerivativeWeight (E s)
        (kacOriginJetSupport (t s) (1 / 32) (1 / 4) (w s)) (t s) (⌈(1 / 8 : ℝ) * w s⌉₊ + j.val) i| := by
      simpa only [b, shallowSelectedJetWeight, filteredNormalizedDerivativeWeight, w] using
        maskedPhaseLinearWeight_abs_le (shallowSelectedJetWeight η (h s) (t s) (E s)) (α s.1) (hα s.1) (J s) j i
    have hUpper (i : ℕ) (hi : i ∈ Finset.Ico ⌈16 * (2 : ℝ) ^ s.2 * w s⌉₊ (n s + 1) ∩ physicalDyadicBlock k) :
        16 * (2 : ℝ) ^ s.2 * w s ≤ (i : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_inter.mp hi).1).1)
    exact hTail (E s) _ _ (t s) ((1 / 4 : ℝ) * w s / t s) (⌊(t s)⁻¹⌋₊ : ℝ) (w s)
      (⌈(1 / 8 : ℝ) * w s⌉₊ + j.val) s.2 k (b s j)
      (ht s hsS) ((htT s hsS).trans (hT₀Small.trans (by norm_num))) hR hℓ hStep
      (hHTail.trans (hLarge s hsS)) (hCap s hsS) (by dsimp only [w]; exact_mod_cast hqh) hScalePos hSlope hPeak
      (hDyadic s hsS).1 Finset.inter_subset_right hUpper (fun i _ => hDom i)
  have hDim (s : Bool × ℕ) : (d s : ℝ) ≤ w s :=
    (Nat.floor_le (mul_nonneg hη.le (hw s).le)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hηOne (hw s).le)
  have hBound := measureReal_disjoint_window_full_linear_jets_le_exp hInd hX U w hw hU d n N b z
    (fun s => Real.exp (-(1 / 256 : ℝ) * w s)) (fun s => Real.exp (-(1 / 512 : ℝ) * w s))
    (by norm_num : (0 : ℝ) < 1 / 256) hA.le (fun s _ => (Real.exp_pos _).le)
    (fun s hs => small_jet_prefix_tolerance (hH.trans (hLarge s (hUS hs))))
    (fun s hs => hCut s (hUS hs)) (fun s hs => hCover s (hUS hs)) hFreshU hTailU
    (fun s hs => hWeight (w s) (d s) N s.2 (hHWeight.trans (hLarge s (hUS hs))) (hDim s))
  have hSub : (⋂ s ∈ S, {ω | ∀ j : Fin (d s), |linearCoefficientJet (b s)
      (Finset.range (n s + 1)) (fun i => X i ω) j - z s j| ≤ Real.exp (-(1 / 256 : ℝ) * w s)}) ⊆
      ⋂ s ∈ U, {ω | ∀ j : Fin (d s), |linearCoefficientJet (b s)
      (Finset.range (n s + 1)) (fun i => X i ω) j - z s j| ≤ Real.exp (-(1 / 256 : ℝ) * w s)} := by
    intro ω hω
    exact Set.mem_iInter.mpr (fun s => Set.mem_iInter.mpr (fun hs => Set.mem_iInter.mp (Set.mem_iInter.mp hω s) (hUS hs)))
  refine (measureReal_mono hSub).trans (hBound.trans (Real.exp_le_exp.mpr ?_))
  dsimp only [Λ]
  have h := mul_le_mul_of_nonneg_left hMass hL.le
  nlinarith only [h]

end KacFiniteMomentLimitSet
