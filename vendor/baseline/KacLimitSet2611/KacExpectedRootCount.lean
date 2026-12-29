import KacLimitSet2611.KacMarginalRootCountLimit
import KacLimitSet2611.RootCountCenterLimits

/-! Section 5.1. Finite expectations and a lower asymptotic bound follow
from the convergence in probability. Centering transformations apply
to every deterministic center with the specified first-order limit. -/
open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacRealRootCount (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  realRootCount (kacPolynomial ξ n) univ

noncomputable def kacExpectedRootCount (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ ξ, kacRealRootCount ξ n ∂iidCoefficientMeasure ν

theorem kacRealRootCount_le_degree (ξ : ℕ → ℝ) (n : ℕ) :
    kacRealRootCount ξ n≤(n:ℝ) := by
  have hD : (kacPolynomial ξ n).natDegree≤n := by
    unfold kacPolynomial
    apply natDegree_sum_le_of_forall_le
    exact fun j hj => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  unfold kacRealRootCount realRootCount
  simp only [Set.mem_univ,Finset.filter_true]
  exact_mod_cast ((Multiset.toFinset_card_le (m:=(kacPolynomial ξ n).roots)).trans
    ((card_roots' _).trans hD))

theorem integrable_kacRealRootCount {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) :
    Integrable (fun ξ => kacRealRootCount ξ n) (iidCoefficientMeasure ν) := by
  have hm : Measurable (fun ξ => kacRealRootCount ξ n) :=
    (Measurable.of_discrete : Measurable (fun i : ℕ => (i:ℝ))).comp
      (measurable_realRootCount_kacPolynomial_univ n)
  apply hm.aestronglyMeasurable |> Integrable.of_bound (C:=(n:ℝ))
  exact Eventually.of_forall (fun ξ => by
    rw [Real.norm_of_nonneg (show 0≤kacRealRootCount ξ n from Nat.cast_nonneg _)]
    exact kacRealRootCount_le_degree ξ n)

theorem integral_normalizedRootCount_eq_expected_div_log (ν : Measure ℝ) (n : ℕ) :
    (∫ ξ, normalizedRootCount ξ univ n ∂iidCoefficientMeasure ν)=
      kacExpectedRootCount ν n/Real.log (n:ℝ) := by
  unfold normalizedRootCount kacExpectedRootCount kacRealRootCount
  exact integral_div _ _

theorem eventually_lt_expected_div_log_of_tendstoInMeasure
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hT : TendstoInMeasure (iidCoefficientMeasure ν) (fun n ξ => normalizedRootCount ξ univ n)
      atTop (fun _ => 2/Real.pi))
    {a : ℝ} (ha : a<2/Real.pi) :
    ∀ᶠ n in atTop, a<kacExpectedRootCount ν n/Real.log (n:ℝ) := by
  let μ := iidCoefficientMeasure ν
  let f (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ univ n
  let c := (2:ℝ)/Real.pi
  have hc : 0<c := div_pos (by norm_num) Real.pi_pos
  let b := (max a 0+c)/2
  have hB : b<c := by unfold b; linarith only [max_lt ha hc]
  have hA : a<b := by unfold b; linarith only [le_max_left a 0,ha]
  have hb : 0<b := by unfold b; positivity
  let S (n : ℕ) := {ξ : ℕ → ℝ | b≤f n ξ}
  have hM (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const (measurable_normalizedRootCount_univ n)
  let D (n : ℕ) := {ξ : ℕ → ℝ | c-b≤‖f n ξ-c‖}
  have hSub (n : ℕ) : (S n)ᶜ⊆D n := by
    intro ξ hξ
    change ¬ b≤f n ξ at hξ
    change c-b≤‖f n ξ-c‖
    rw [Real.norm_eq_abs]
    linarith only [lt_of_not_ge hξ,neg_le_abs (f n ξ-c)]
  have hD : Tendsto (fun n => μ.real (D n)) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp hT) (c-b) (sub_pos.mpr hB)
  have hSmall : Tendsto (fun n => μ.real ((S n)ᶜ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono (hSub n))
  have hMass : Tendsto (fun n => b*μ.real (S n)) atTop (𝓝 b) := by
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub hSmall).const_mul b
    simp only [sub_zero,mul_one] at hh
    refine hh.congr (fun n => ?_)
    rw [measureReal_compl (hM n),probReal_univ,sub_sub_cancel]
  have hLower (n : ℕ) : b*μ.real (S n)≤∫ ξ, f n ξ ∂μ := by
    have hInt : Integrable (f n) μ := integrable_kacRealRootCount (ν:=ν) n |>.div_const _
    have hh : (S n).indicator (fun _ => b) ≤ᵐ[μ] f n := by
      apply Eventually.of_forall
      intro ξ
      by_cases h : ξ∈S n
      · rw [indicator_of_mem h]
        exact h
      · rw [indicator_of_notMem h]
        exact normalizedRootCount_nonneg ξ univ n
    have h := integral_mono_ae ((integrable_const b).indicator (hM n)) hInt hh
    rwa [integral_indicator_const _ (hM n),smul_eq_mul,mul_comm (μ.real (S n))] at h
  filter_upwards [hMass.eventually (eventually_gt_nhds hA)] with n hn
  rw [←integral_normalizedRootCount_eq_expected_div_log]
  exact hn.trans_le (hLower n)

theorem iidKac_expected_div_log_eventually_gt_of_finite_absolute_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : 0 < ∫ x : ℝ,x^2 ∂ν)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν)
    {a : ℝ} (ha : a<2/Real.pi) :
    ∀ᶠ n in atTop, a<kacExpectedRootCount ν n/Real.log (n:ℝ) :=
  eventually_lt_expected_div_log_of_tendstoInMeasure
    (iidKac_total_tendstoInMeasure_of_finite_absolute_moment hme hsq hδ hMoment) ha

end KacLimitSet2611
