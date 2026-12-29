import KacLimitSet2611.KacWeakMomentTheorem
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Reversal identifies the marginal law of the exterior count up to
three boundary roots. Together with the inner strong law this proves
convergence in probability of the whole-line normalized count. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

private theorem normalizedRootCount_exterior_le_reversePrefix_inner (ξ : ℕ → ℝ) (n : ℕ) :
    normalizedRootCount ξ {x | 1 < |x|} n ≤
      normalizedRootCount (reverseCoefficientPrefix n ξ) (Icc (-1:ℝ) 1) n := by
  have he : kacPolynomial (reverseCoefficientPrefix n ξ) n =
      kacPolynomial (reverseKacCoefficients n ξ) n := by
    unfold kacPolynomial
    apply Finset.sum_congr rfl
    intro j hj
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hm : reverseCoefficientPrefix n ξ j=reverseKacCoefficients n ξ j := by
      change ξ (if j ≤ n then n-j else j)=ξ (n-j)
      rw [if_pos hle]
    rw [hm]
  unfold normalizedRootCount
  rw [he,←realRootCount_reverse_unit_eq_exterior ξ n]
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
  exact_mod_cast realRootCount_mono (kacPolynomial (reverseKacCoefficients n ξ) n)
    (show Ioo (-1:ℝ) 1 \ {0} ⊆ Icc (-1:ℝ) 1 from fun _ h => Ioo_subset_Icc_self h.1)

theorem iidKac_total_tendstoInMeasure_of_inner_strong_law
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hI : ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi))) :
    TendstoInMeasure (iidCoefficientMeasure ν) (fun n ξ => normalizedRootCount ξ univ n)
      atTop (fun _ => 2/Real.pi) := by
  let μ := iidCoefficientMeasure ν
  let c := (1:ℝ)/Real.pi
  let I (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ (Icc (-1:ℝ) 1) n
  let E (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ {x | 1 < |x|} n
  let R (n : ℕ) (ξ : ℕ → ℝ) := I n (reverseCoefficientPrefix n ξ)
  have hM (n : ℕ) : Measurable (I n) := measurable_normalizedRootCount_Icc n (-1) 1
  have hTI : TendstoInMeasure μ I atTop (fun _ => c) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hM n).aestronglyMeasurable)
      hI
  have hErr : Tendsto (fun n : ℕ => 3/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  let B (n : ℕ) := {ξ : ℕ → ℝ | ε/3 ≤ |I n ξ-c|}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_le measurable_const (((hM n).sub measurable_const).abs)
  have hlim : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0) := by
    simpa only [B,Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp hTI)
      (ε/3) (by positivity)
  have hSum := hlim.add hlim
  rw [zero_add] at hSum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
  · exact Eventually.of_forall (fun _ => measureReal_nonneg)
  · filter_upwards [hErr.eventually (eventually_lt_nhds (show 0<ε/3 by positivity))] with n hn
    let A := reverseCoefficientPrefix n ⁻¹' B n
    have hEq : μ.real A=μ.real (B n) :=
      (measurePreserving_reverseCoefficientPrefix ν n).measureReal_preimage (hB n).nullMeasurableSet
    have hSub : {ξ : ℕ → ℝ | ε≤‖normalizedRootCount ξ univ n-2/Real.pi‖}⊆B n ∪ A := by
      intro ξ hξ
      by_contra! hh
      have h₁ : |I n ξ-c|<ε/3 := lt_of_not_ge (fun h => hh (Or.inl h))
      have h₂ : |R n ξ-c|<ε/3 := lt_of_not_ge (fun h => hh (Or.inr h))
      have hr : E n ξ ≤ R n ξ := normalizedRootCount_exterior_le_reversePrefix_inner ξ n
      have hr' := normalizedRootCount_reversePrefix_inner_le_exterior_add ξ n
      change R n ξ≤E n ξ+3/Real.log (n:ℝ) at hr'
      have h₃ : |E n ξ-R n ξ|<ε/3 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hr)]
        linarith only [hr',hn]
      change ε≤‖normalizedRootCount ξ univ n-2/Real.pi‖ at hξ
      rw [Real.norm_eq_abs,normalizedRootCount_inner_add_exterior] at hξ
      change ε≤|I n ξ+E n ξ-2/Real.pi| at hξ
      rw [show I n ξ+E n ξ-2/Real.pi=
          (I n ξ-c)+(R n ξ-c)+(E n ξ-R n ξ) by unfold c; ring] at hξ
      have ht := abs_add_le ((I n ξ-c)+(R n ξ-c)) (E n ξ-R n ξ)
      have ht' := abs_add_le (I n ξ-c) (R n ξ-c)
      linarith only [hξ,ht,ht',h₁,h₂,h₃]
    calc
      _ ≤ μ.real (B n ∪ A) := measureReal_mono hSub
      _ ≤ μ.real (B n)+μ.real A := measureReal_union_le _ _
      _ = _ := by rw [hEq]

theorem iidKac_total_tendstoInMeasure_of_finite_absolute_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : 0 < ∫ x : ℝ,x^2 ∂ν)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν) :
    TendstoInMeasure (iidCoefficientMeasure ν) (fun n ξ => normalizedRootCount ξ univ n)
      atTop (fun _ => 2/Real.pi) :=
  iidKac_total_tendstoInMeasure_of_inner_strong_law
    (iidKac_ae_inner_strong_law_of_finite_absolute_moment_of_positive_second_moment hme hsq hδ hMoment)

end KacLimitSet2611
