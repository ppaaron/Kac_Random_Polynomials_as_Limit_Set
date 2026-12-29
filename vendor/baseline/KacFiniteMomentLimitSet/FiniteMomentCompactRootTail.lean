import KacFiniteMomentLimitSet.CompactConditionalRootTail
import KacFiniteMomentLimitSet.UniformCappedSmallSupport
import KacFiniteMomentLimitSet.CappedEventSections
import KacFiniteMomentLimitSet.FrozenShallowData
import KacFiniteMomentLimitSet.UniformCappedCoefficientLaws

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem finite_moment_compact_root_tail_on_small_outlier_event
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hrR : r < Real.exp (-2 * c)) :
    ∃ L₀ η : ℝ, 1 ≤ L₀ ∧ 0 < η ∧ η < 1 ∧ ∀ q > 0, q ≤ 1 →
      ∃ b > 0, ∀ L ≥ L₀, ∀ n k V ℓ : ℕ, k + V ≤ n →
      (iidCoefficientMeasure ν).real
        ({ξ | (finiteOutlierIndices (outlierThreshold L) n ξ).card ≤ k} ∩
        {ξ | 2 * (compactDeletedRootBudget L b c r k V ℓ + 1) <
          ∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)}) ≤
        q ^ ℓ + (1 - η) ^ V := by
  classical
  obtain ⟨L₀, rC, η, hL₀, hrC, hη, hηOne, hAt, hSmall⟩ :=
    uniform_capped_anchor_and_small_support hp hM hMean0 hSecond1
  refine ⟨L₀, η, hL₀, hη, hηOne, ?_⟩
  intro q hq hqOne
  obtain ⟨b, hb, hbrC, hRatioLaw⟩ := hSmall q hq
  refine ⟨b, hb, ?_⟩
  intro L hL₀L n k V ℓ hn
  have hL : 1 ≤ L := hL₀.trans hL₀L
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let τ := outlierThreshold L
  have hCut (i : ℕ) : L₀ ≤ τ i := hL₀L.trans (outlierThreshold_minimum hLpos.le i)
  have hMass (i : ℕ) : ν (truncationSet (τ i)) ≠ 0 := by
    have h := (hAt (τ i) (hCut i)).1
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at h
    norm_num at h
  letI : ∀ i, IsProbabilityMeasure (smallCoefficientLaw ν (τ i)) := fun i => (hAt (τ i) (hCut i)).2.1
  let P := Measure.infinitePi (fun i => smallCoefficientLaw ν (τ i))
  have hEval (i : ℕ) : MeasurePreserving (fun ζ : ℕ → ℝ => ζ i) P (smallCoefficientLaw ν (τ i)) :=
    measurePreserving_eval_infinitePi _ i
  have hRawBound (i : ℕ) : ∀ᵐ ζ ∂P, |ζ i| ≤ L * Real.sqrt ((i : ℝ) + 1) := by
    filter_upwards [(hEval i).quasiMeasurePreserving.ae (smallCoefficientLaw_ae_bounded ν (τ i))] with ζ hζ
    simpa only [τ, outlierThreshold_eq_sqrt] using hζ
  have hRatio (i : ℕ) : P.real {ζ : ℕ → ℝ | ζ i ≠ 0 ∧ |ζ i| < b} ≤ q * P.real {ζ : ℕ → ℝ | ζ i ≠ 0} := by
    have hMeasB : MeasurableSet {x : ℝ | x ≠ 0 ∧ |x| < b} :=
      (measurableSet_singleton (0 : ℝ)).compl.inter (measurableSet_lt measurable_id.abs measurable_const)
    have hMeasU : MeasurableSet {x : ℝ | x ≠ 0} := by
      simpa only [Set.compl_singleton_eq] using (measurableSet_singleton (0 : ℝ)).compl
    change P.real ((fun ζ : ℕ → ℝ => ζ i) ⁻¹' {x : ℝ | x ≠ 0 ∧ |x| < b}) ≤
      q * P.real ((fun ζ : ℕ → ℝ => ζ i) ⁻¹' {x : ℝ | x ≠ 0})
    rw [(hEval i).measureReal_preimage hMeasB.nullMeasurableSet,
      (hEval i).measureReal_preimage hMeasU.nullMeasurableSet]
    exact hRatioLaw (τ i) (hCut i)
  have hNoAnchor (i : ℕ) : P.real {ζ : ℕ → ℝ | |ζ i| < b} ≤ 1 - η := by
    have hP : MeasurableSet {x : ℝ | rC ≤ |x|} := measurableSet_le measurable_const measurable_id.abs
    have hSub : {x : ℝ | |x| < b} ⊆ {x : ℝ | rC ≤ |x|}ᶜ := by
      intro x hx hStrong
      change |x| < b at hx
      change rC ≤ |x| at hStrong
      linarith only [hx, hbrC, hStrong]
    have hSum := probReal_add_probReal_compl (μ := smallCoefficientLaw ν (τ i)) hP
    have hMono := measureReal_mono (μ := smallCoefficientLaw ν (τ i)) hSub
    have hAnchor := (hAt (τ i) (hCut i)).2.2
    have hLawBound : (smallCoefficientLaw ν (τ i)).real {x : ℝ | |x| < b} ≤ 1 - η := by
      linarith only [hSum, hMono, hAnchor]
    change P.real ((fun ζ : ℕ → ℝ => ζ i) ⁻¹' {x : ℝ | |x| < b}) ≤ _
    have hMeas : MeasurableSet {x : ℝ | |x| < b} := measurableSet_lt measurable_id.abs measurable_const
    rw [(hEval i).measureReal_preimage hMeas.nullMeasurableSet]
    exact hLawBound
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices τ n ξ).card ≤ k}
  let B : Set (ℕ → ℝ) := {ξ | 2 * (compactDeletedRootBudget L b c r k V ℓ + 1) <
    ∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)}
  have hG : MeasurableSet G := measurableSet_le (measurable_finiteOutlierIndices_card τ n) measurable_const
  have hCount (σ : Bool) : Measurable (fun ξ : ℕ → ℝ =>
      (realRootCount (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)) := by
    apply (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
    apply (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc).comp
    fun_prop
  have hB : MeasurableSet B := measurableSet_lt measurable_const (Finset.measurable_sum _ (fun σ _ => hCount σ))
  have hInvariant : ∀ᵐ z ∂cappedRowMeasure ν τ, cappedFilledRow τ z ∈ G ↔ z.1 ∈ G := by
    simpa only [τ, G] using capped_fill_outlier_predicate_invariant L hMass n (fun J _ => J.card ≤ k)
  have hTailNonneg : 0 ≤ q ^ ℓ + (1 - η) ^ V := add_nonneg (pow_nonneg hq.le _)
    (pow_nonneg (sub_nonneg.mpr hηOne.le) _)
  apply capped_event_probability_le_of_sections τ hMass G B hG hB hInvariant hTailNonneg
  intro a ha
  let J := finiteOutlierIndices τ n a
  let F (ζ : ℕ → ℝ) := cappedFilledRow τ (a, ζ)
  have hF (ζ : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) (hiJ : i ∉ J) : F ζ i = ζ i := by
    have hSmall : |a i| ≤ τ i := by
      by_contra h
      exact hiJ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), lt_of_not_ge h⟩)
    simp only [F, cappedFilledRow, reconstructHeterogeneousArray, conditionalReconstruct,
      truncationSet, Set.mem_setOf_eq, if_pos hSmall]
  have hInd : iIndepFun (fun i (ζ : ℕ → ℝ) => ζ i) P :=
    iIndepFun_infinitePi (P := fun i => smallCoefficientLaw ν (τ i)) (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  exact independent_compact_root_tail_after_revealing (fun i (ζ : ℕ → ℝ) => ζ i)
    (fun i => measurable_pi_apply i) hInd F J α hα ha hLpos hb hc hr hrR hn hq.le hqOne hηOne.le
    hRawBound hF (fun i _ _ => hRatio i) (fun i _ => hNoAnchor i)

end KacFiniteMomentLimitSet
