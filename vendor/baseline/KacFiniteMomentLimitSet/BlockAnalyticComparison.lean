import KacFiniteMomentLimitSet.BlockAnalyticProbabilities
import KacFiniteMomentLimitSet.AnalyticBlockGeometry
import KacFiniteMomentLimitSet.SignedRowProbability
import KacFiniteMomentLimitSet.UniformCouplingTolerance
import KacFiniteMomentLimitSet.VarianceCorrection
import KacFiniteMomentLimitSet.TruncatedRowDecomposition
import KacFiniteMomentLimitSet.UniformMomentScales

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def signedCouplingBadEvent {Ω : Type*} (ν : Measure ℝ) (p B A u a : ℝ) (d N : ℕ)
    (η : Ω → ℕ → ℝ) (G : Ω → ℤ → ℝ) : Set Ω :=
  {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n : ℕ, n + 1 ≤ N ∧ ∃ z : ℂ,
    0 ≤ z.re ∧ a ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧ 2 * complexCouplingErrorBound A ((p - 2) / 512) B u d a <
      ‖complexNormalizedSection (fun j => σ ^ j * (η ω (n - j) - truncationMean ν B -
        Real.sqrt (truncationVariance ν B) * gaussianForwardCoefficients (G ω) (n - j))) n z‖}

noncomputable def blockAnalyticComparisonBadEvent {Ω : Type*} (p κ D T q : ℝ)
    (X : Ω → ℕ → ℝ) (G : Ω → ℤ → ℝ) : Set Ω :=
  {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n : ℕ, Real.exp T ≤ (n : ℝ) ∧ n + 1 ≤ analyticBlockSize T ∧ ∃ z : ℂ,
    z.re ∈ Icc (Real.log (sparseBlockScale T q : ℝ) / 2) (gaussianCoreRight T) ∧ |z.im| ≤ 1 / 4 ∧
      Real.exp (-D * T ^ κ) < ‖smallReversedComplexSection (X ω) (sparseBlockScale T q) p n σ z -
        complexGaussianDegreeRaw n (G ω) σ z‖}

set_option maxHeartbeats 1200000 in
theorem eventually_block_analytic_comparison_tail {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p κ A E : ℝ}
    (hp : 2 < p) (hp₁ : p < 3) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hA : 0 ≤ A) (hE : 0 ≤ E) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 1 ≤ q → q ≤ T ^ ((1 - κ) / 2) →
      let m := sparseBlockScale T q
      let B := (m : ℝ) ^ (2 / (p + 2))
      let d := momentCouplingLength m p
      let N := analyticBlockSize T
      ∀ R : Measure Ω, IsProbabilityMeasure R → ∀ X η : Ω → ℕ → ℝ, ∀ G : Ω → ℤ → ℝ,
        MeasurePreserving G R gaussianBilateralMeasure →
        MeasurePreserving (fun ω => fun i => (X ω i, η ω i)) R
          (Measure.infinitePi (fun _ : ℕ => filledPairLaw ν B)) →
        R.real (signedCouplingBadEvent ν p B A ((E + 8) * T) (Real.log (m : ℝ) / 2) d N η G) ≤
          12 * ((N : ℝ) + 1) ^ 2 * Real.exp (-((E + 8) * T)) →
        R.real (blockAnalyticComparisonBadEvent p κ D T q X G) ≤ Real.exp (-E * T) := by
  have hMassNat : ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ ν.real (truncationSet ((m : ℝ) ^ (2 / (p + 2)))) := by
    have hGrowth := (tendsto_rpow_atTop (show 0 < 2 / (p + 2) by positivity)).comp tendsto_natCast_atTop_atTop
    exact (hGrowth.eventually (eventually_truncation_mass_lower (by linarith only [hp] : 0 < p) hM)).mono (fun _ h => h.2)
  have hMass := sparseBlockScale_uniform_eventually hκ hMassNat
  have hCoupling := sparseBlockScale_uniform_signed_coupling_tolerance hp hp₁ hκ hκ₁ hA
    (show 0 ≤ E + 8 by linarith only [hE]) 0 (D + 1)
  have hResidual := eventually_residual_rectangle_row_probability (Ω := Ω) hp hM hκ hκ₁ (D + 1) (E + 6)
  have hGaussian := eventually_gaussian_rectangle_row_probability (Ω := Ω) hκ hκ₁ (show 0 ≤ E + 6 by linarith only [hE])
  have hBias := sparseBlockScale_uniform_signed_bias_tolerance hp hM hκ hκ₁ (D + 1)
  have hVariance := sparseBlockScale_uniform_variance_correction hp hM hMean hSecond hκ hκ₁ (32 * (E + 36)) (D + 1)
  have hTail := gaussian_core_tail_uniform_tolerance hκ₁ (show 0 ≤ E + 6 by linarith only [hE]) (D + 1)
  have hConstants := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).eventually
    (eventually_ge_atTop (max 192 gaussianEnvelopeConstant))
  have hSix := (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hκ)).eventually (eventually_ge_atTop (6 : ℝ))
  filter_upwards [hMass, hCoupling, hResidual, hGaussian, hBias, hVariance, hTail, hConstants, hSix,
    eventually_signed_rows_exponential_budget (E + 4), eventually_ge_atTop (1 : ℝ)] with
    T hMass hCoupling hResidual hGaussian hBias hVariance hTail hConstants hSix hRows hT
  intro q hq hqSmall m B d N R hR X η G hG hPair hCouplingTail
  letI : IsProbabilityMeasure R := hR
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hm : 0 < m := sparseBlockScale_pos T q
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmUpper : (m : ℝ) ≤ 4 * Real.exp T := (sparseBlockScale_upper_exponential hT₀ hq).trans (by nlinarith only [Real.exp_pos T])
  have hN : (N : ℝ) + 1 ≤ 4 * Real.exp T := analyticBlockSize_upper hT₀
  have hB : 1 ≤ B := Real.one_le_rpow hm₁ (by positivity)
  have hMass' := hMass q hq₀ hqSmall
  have hMass₀ := truncation_mass_ne_zero hMass'
  let a := Real.log (m : ℝ) / 2
  let b := gaussianCoreRight T
  let τ := Real.exp (-(D + 1) * T ^ κ)
  let Cbad := signedCouplingBadEvent ν p B A ((E + 8) * T) a d N η G
  let Rrow (σ : ℝ) (n : ℕ) : Set Ω := {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ 1 / 4 ∧
    2 * τ < ‖complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (fun i => (X ω i, η ω i)) j) n z‖}
  let Grow (σ : ℝ) (n : ℕ) : Set Ω := {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ 1 / 4 ∧
    32 * ((E + 36) * T) < ‖complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients (G ω) (n - j)) n z‖}
  let Rbad : Set Ω := {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n : ℕ, n < N ∧ ω ∈ Rrow σ n}
  let Gbad : Set Ω := {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n : ℕ, n < N ∧ ω ∈ Grow σ n}
  let Nbad : Set Ω := {ω | ∃ j : ℕ, (E + 6) * T * ((j : ℝ) + 1) < |gaussianNegativeCoefficients (G ω) j|}
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg hm₁) (by norm_num)
  have hb : b ≤ T := by dsimp only [b, gaussianCoreRight]; linarith only [Real.log_nonneg hT, hT]
  have hSub : blockAnalyticComparisonBadEvent p κ D T q X G ⊆ ((Cbad ∪ Rbad) ∪ Gbad) ∪ Nbad := by
    rintro ω ⟨σ, hσ, n, hnLower, hn, z, hz, hy, hBad⟩
    by_contra hNot
    have hC : ω ∉ Cbad := fun h => hNot (Or.inl (Or.inl (Or.inl h)))
    have hR : ω ∉ Rbad := fun h => hNot (Or.inl (Or.inl (Or.inr h)))
    have hG' : ω ∉ Gbad := fun h => hNot (Or.inl (Or.inr h))
    have hN' : ω ∉ Nbad := fun h => hNot (Or.inr h)
    have hn' : n < N := by omega
    have hErrorC : ‖complexNormalizedSection (fun j => σ ^ j * (η ω (n - j) - truncationMean ν B -
        Real.sqrt (truncationVariance ν B) * gaussianForwardCoefficients (G ω) (n - j))) n z‖ ≤ τ := by
      have hTolerance : 2 * complexCouplingErrorBound A ((p - 2) / 512) B ((E + 8) * T) d a ≤ τ := by
        simpa only [sub_zero] using hCoupling q hq₀ hqSmall
      apply le_trans _ hTolerance
      exact le_of_not_gt (fun h => hC ⟨σ, hσ, n, hn, z, ha.trans hz.1, hz.1, hy, h⟩)
    have hErrorR : ‖complexNormalizedSection (fun j => σ ^ j * centeredResidualRow ν B m p n (fun i => (X ω i, η ω i)) j) n z‖ ≤ 2 * τ :=
      le_of_not_gt (fun h => hR ⟨σ, hσ, n, hn', z, hz, hy, h⟩)
    have hFinite : ‖complexNormalizedSection (fun j => σ ^ j * gaussianForwardCoefficients (G ω) (n - j)) n z‖ ≤ (32 * (E + 36)) * T := by
      have h := le_of_not_gt (fun h => hG' ⟨σ, hσ, n, hn', z, hz, hy, h⟩)
      convert h using 1 <;> ring
    have hErrorV := hVariance q hq₀ hqSmall hB hMass' _ hFinite
    have hErrorB := hBias q hq₀ hqSmall n σ hσ z (ha.trans hz.1) hy
    have hNegative (j : ℕ) : |gaussianNegativeCoefficients (G ω) j| ≤ (E + 6) * T * ((j : ℝ) + 1) :=
      le_of_not_gt (fun h => hN' ⟨j, h⟩)
    have hErrorT := hTail n hnLower (G ω) hNegative σ hσ z (ha.trans hz.1) hy hz.2
    have hSum := smallReversedComplexSection_error_bound hMass₀ (by linarith only [hp] : 1 ≤ p) hM hMean (X ω) (η ω) (G ω) m n σ z
    rw [norm_sub_rev] at hErrorT
    have hBound : ‖smallReversedComplexSection (X ω) m p n σ z - complexGaussianDegreeRaw n (G ω) σ z‖ ≤ 6 * τ := by
      linarith only [hSum, hErrorC, hErrorR, hErrorV, hErrorB, hErrorT]
    have hSmall : 6 * τ ≤ Real.exp (-D * T ^ κ) := by
      calc
        _ ≤ Real.exp (T ^ κ) * τ := mul_le_mul_of_nonneg_right hSix (Real.exp_pos _).le
        _ = _ := by dsimp only [τ]; rw [← Real.exp_add]; congr 1; ring
    exact (not_lt_of_ge (hBound.trans hSmall)) hBad
  have hProbR : R.real Rbad ≤ Real.exp (-((E + 4) * T)) := by
    apply (signed_row_union_probability Rrow N (Real.exp (-((E + 6) * T))) ?_).trans
    · simpa only [show E + 4 + 2 = E + 6 by ring, neg_mul] using hRows N hN
    · intro σ hσ n hn
      have hnCast' : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (show n + 1 ≤ N + 1 by omega)
      have hnCast := hnCast'.trans hN
      simpa only [Rrow, a, b, τ, neg_mul] using
        hResidual q hq₀ hqSmall hmUpper R hR (fun ω => fun i => (X ω i, η ω i)) hPair hMass₀ n hnCast σ hσ
  have hProbG : R.real Gbad ≤ Real.exp (-((E + 4) * T)) := by
    apply (signed_row_union_probability Grow N (Real.exp (-((E + 6) * T))) ?_).trans
    · simpa only [show E + 4 + 2 = E + 6 by ring, neg_mul] using hRows N hN
    · intro σ hσ n hn
      by_cases hab : a ≤ b
      · simpa only [Grow, show E + 6 + 30 = E + 36 by ring, neg_mul] using
          hGaussian R hR (fun ω => gaussianForwardCoefficients (G ω)) (gaussianForwardCoefficients_preserving.comp hG)
            a b ha hab hb n N hn.le hN σ hσ
      · have hEmpty : Grow σ n = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro ω ⟨z, hz, _⟩
          exact hab (hz.1.trans hz.2)
        rw [hEmpty, measureReal_empty]
        exact (Real.exp_pos _).le
  have hConst192 : 192 ≤ Real.exp (2 * T) := (le_max_left _ _).trans hConstants
  have hConstEnv : gaussianEnvelopeConstant ≤ Real.exp (2 * T) := (le_max_right _ _).trans hConstants
  have hProbC : R.real Cbad ≤ Real.exp (-((E + 4) * T)) := by
    apply hCouplingTail.trans
    calc
      _ ≤ 12 * (4 * Real.exp T) ^ 2 * Real.exp (-((E + 8) * T)) := by gcongr
      _ = 192 * Real.exp (-((E + 6) * T)) := by
        rw [show -((E + 6) * T) = 2 * T + -((E + 8) * T) by ring, Real.exp_add,
          show 2 * T = T + T by ring, Real.exp_add]
        ring
      _ ≤ Real.exp (2 * T) * Real.exp (-((E + 6) * T)) := mul_le_mul_of_nonneg_right hConst192 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hProbN : R.real Nbad ≤ Real.exp (-((E + 4) * T)) := by
    have hEnv := gaussian_envelope_tail_of_preserving (gaussianNegativeCoefficients_preserving.comp hG)
      (T := (E + 6) * T) (by nlinarith only [hE, hT])
    apply hEnv.trans
    calc
      _ ≤ Real.exp (2 * T) * Real.exp (-((E + 6) * T)) := mul_le_mul_of_nonneg_right hConstEnv (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hUnion : R.real (((Cbad ∪ Rbad) ∪ Gbad) ∪ Nbad) ≤ 4 * Real.exp (-((E + 4) * T)) := by
    apply (measureReal_union_le _ _).trans
    have hCR := (measureReal_union_le Cbad Rbad).trans (add_le_add hProbC hProbR)
    have hCRG := (measureReal_union_le (Cbad ∪ Rbad) Gbad).trans (add_le_add hCR hProbG)
    linarith only [add_le_add hCRG hProbN]
  apply (measureReal_mono hSub).trans (hUnion.trans ?_)
  have hFour : 4 ≤ Real.exp (4 * T) := by
    have h := Real.add_one_le_exp (4 * T)
    linarith only [h, hT]
  calc
    _ ≤ Real.exp (4 * T) * Real.exp (-((E + 4) * T)) := mul_le_mul_of_nonneg_right hFour (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
