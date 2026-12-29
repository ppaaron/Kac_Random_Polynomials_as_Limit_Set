import KacFiniteMomentLimitSet.GaussianCoreReferenceHits
import KacFiniteMomentLimitSet.SelectedSplicedCoreAE
import KacFiniteMomentLimitSet.IndependentCopyHitTransfer
import KacFiniteMomentLimitSet.QuantitativeCommonRepresentation
import KacFiniteMomentLimitSet.SelectedArrayRows
import KacFiniteMomentLimitSet.ExteriorCoreError
import KacFiniteMomentLimitSet.CountHitTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 4800000 in
theorem finite_moment_transfer_frequent_neighborhood
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p) (hp₁ : p < 3)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (A : Set ℕ) (c : ℝ)
    (hGaussian : ∀ᵐ g ∂gaussianCoefficientMeasure,
      SubsequenceLimitAlong A (normalizedRootCount g {x | 1 < |x|}) c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ᶠ b : ℕ in atTop, ξ ∈ originalExteriorHitSet A c δ b := by
  obtain ⟨q, _hMono, hOne, hTop, hSmall, hGeometry, _hLeftRatio, hSqrt⟩ := exists_transfer_window_scales
  let qN (b : ℕ) : ℝ := (q (dyadicLogScale b) : ℝ)
  have hOneN (b : ℕ) : 1 ≤ qN b := by dsimp only [qN]; exact_mod_cast hOne (dyadicLogScale b)
  have hSmallN : ∀ᶠ b : ℕ in atTop, qN b ≤ dyadicLogScale b ^ ((1 - (7 / 8 : ℝ)) / 2) := by
    simpa only [qN, show (1 - (7 / 8 : ℝ)) / 2 = 1 / 16 by norm_num] using dyadicLogScale_tendsto.eventually hSmall
  obtain ⟨d, R, hR, hX, G, hG, hData, hTail⟩ := finite_moment_common_path_quantitative_representation
    hp hp₁ hM hMean hSecond (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
    qN hOneN hSmallN 2
  letI : IsProbabilityMeasure R := hR
  let P := Measure.infinitePi (fun _ : ℕ => R)
  let W (b : ℕ) (ω : ℕ → CommonSignedFiniteMomentSpace d) := ω b
  have hW (b : ℕ) : MeasurePreserving (W b) P R := measurePreserving_eval_infinitePi _ b
  let X (b : ℕ) (ω : ℕ → CommonSignedFiniteMomentSpace d) := (ω b).1
  let Gcopy (b : ℕ) (ω : ℕ → CommonSignedFiniteMomentSpace d) := G b (ω b)
  let Y (r : ℕ) := paritySplicedPath r (Prod.fst : CommonSignedFiniteMomentSpace d → ℕ → ℝ)
  have hXP (b : ℕ) : MeasurePreserving (X b) P (iidCoefficientMeasure ν) := hX.comp (hW b)
  have hGP (b : ℕ) : MeasurePreserving (Gcopy b) P gaussianBilateralMeasure := (hG b).comp (hW b)
  have hYP (r : ℕ) : MeasurePreserving (Y r) P (iidCoefficientMeasure ν) :=
    paritySplicedPath_preserving _ hX r
  have hThird : 0 < δ / 3 := by positivity
  let select (b : ℕ) := gaussianCoreSelector q A c (δ / 3) b
  have hSelect (b : ℕ) (i : Fin (2 ^ b)) : MeasurableSet {g : ℤ → ℝ | select b g = i} :=
    (measurableSet_singleton i).preimage (measurable_gaussianCoreSelector q A c (δ / 3) b)
  have hDataP : ∀ᶠ b : ℕ in atTop, IndepFun
      (fun ω => fun i => revealedCoefficient ((dyadicSparseScale qN b : ℝ) ^ (2 / (p + 2))) (X b ω i)) (Gcopy b) P := by
    filter_upwards [hData] with b hb
    have hReveal : Measurable (fun ω : CommonSignedFiniteMomentSpace d => fun i =>
        revealedCoefficient ((dyadicSparseScale qN b : ℝ) ^ (2 / (p + 2))) (ω.1 i)) :=
      measurable_pi_lambda _ (fun i => (revealedCoefficient_measurable _).comp
        ((measurable_pi_apply i).comp measurable_fst))
    exact indepFun_comp_of_preserving (hW b) hReveal (hG b).measurable hb
  have hSparseSum : Summable (fun b => (dyadicSparseScale qN b : ℝ) ^ (-tailExponent p)) :=
    summable_dyadic_sparse_rate (tailExponent_pos hp) qN (fun b => zero_lt_one.trans_le (hOneN b))
      (dyadicLogScale_tendsto.eventually hSqrt)
  have hNo := ae_eventually_no_selected_retained_support_arrays X hXP Gcopy (fun b => (hGP b).measurable)
    (dyadicSparseScale qN) (dyadicSparseScale_pos qN) hp hM hDataP select hSelect
    (fun b (i : Fin (2 ^ b)) => 2 ^ b + i.val) hSparseSum
  have hRep := ae_analytic_representation_after_diagonal W hW Prod.fst G qN p (7 / 8) 2 hTail
  have hRef := gaussian_core_reference_hits q hOne hTop A c hGaussian hThird
  apply independent_copies_frequent_hit_transfer G hG Y (fun r _hr => hYP r)
    (gaussianCoreHitSet q A c (δ / 3)) (measurableSet_gaussianCoreHitSet q A c (δ / 3)) hRef
    (originalExteriorHitSet A c δ) (measurableSet_originalExteriorHitSet A c δ)
  intro r _hr
  have hAgree (j : ℕ) (ω : ℕ → CommonSignedFiniteMomentSpace d) (i : ℕ)
      (hi : i ∈ Finset.Ico (2 ^ (parityDyadicBlock r j - 1)) (2 * 2 ^ parityDyadicBlock r j)) :
      Y r ω i = X (parityDyadicBlock r j) ω i :=
    paritySplicedPath_agrees_on_block r j Prod.fst ω i hi
  have hCore := ae_selected_spliced_core_count_error hp hM hSecond X hXP (Y r) (hYP r) Gcopy hGP q r
    (dyadicLogScale_tendsto.eventually hGeometry) hAgree select hNo hRep hThird
  have hEdge := (hYP r).quasiMeasurePreserving.ae
    (finite_moment_exterior_core_error_one_event hp hp₁ hM hMean hSecond q hOne hTop)
  filter_upwards [hCore, hEdge] with ω hCore hEdge
  filter_upwards [hCore, (parityDyadicBlock_tendsto r).eventually (hEdge (δ / 3) hThird),
    (parityDyadicBlock_tendsto r).eventually (dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)))]
    with j hCore hEdge hT
  intro hHit
  let b := parityDyadicBlock r j
  let n := 2 ^ b + (select b (Gcopy b ω)).val
  have hn : n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b) := selected_degree_mem_dyadic_block b _
  have hCand := gaussianCoreSelector_hits q A c (δ / 3) b (Gcopy b ω) hHit
  have hLogBounds := dyadicLogScale_degree_bounds hn
  have hLog : 0 < Real.log (n : ℝ) := hT.trans_le hLogBounds.1
  have hNear : |normalizedRootCount (Y r ω) {x | 1 < |x|} n - c| < δ :=
    neighborhood_hit_of_two_count_errors hδ hLog hLogBounds.1 (hEdge n hn) hCore hCand.2
  exact ⟨n, hn, hCand.1, hNear⟩

end KacFiniteMomentLimitSet
