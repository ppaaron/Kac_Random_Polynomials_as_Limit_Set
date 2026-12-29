import KacLimitSet2611.KacPrefixReversal
import KacLimitSet2611.EventuallyToFrequently

/-! Reversal of each fixed coefficient prefix turns the inner strong law
into frequent exterior lower bounds on the same iid coefficient space. -/
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KacLimitSet2611

private theorem ae_frequently_reversed_inner_ge
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hI : ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ᶠ n : ℕ in atTop,
      1/Real.pi-ε ≤ normalizedRootCount (reverseCoefficientPrefix n ξ) (Icc (-1:ℝ) 1) n := by
  let A (n : ℕ) := {ξ : ℕ → ℝ | 1/Real.pi-ε ≤ normalizedRootCount ξ (Icc (-1:ℝ) 1) n}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le measurable_const (measurable_normalizedRootCount_Icc n (-1) 1)
  let B (n : ℕ) := reverseCoefficientPrefix n ⁻¹' A n
  have hF := measurePreserving_reverseCoefficientPrefix ν
  apply ae_frequently_of_equal_measure_and_ae_eventually hA
    (fun n => (hA n).preimage (hF n).measurable)
    (fun n => ((hF n).measure_preimage (hA n).nullMeasurableSet).symm)
  filter_upwards [hI] with ξ hξ
  exact hξ.eventually (eventually_ge_nhds (sub_lt_self _ hε))

theorem ae_frequently_kac_total_ge_of_inner_strong_law
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hI : ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi))) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ a : ℝ, a<2/Real.pi →
      ∃ᶠ n : ℕ in atTop, a≤normalizedRootCount ξ univ n := by
  let ε (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hF := ae_all_iff.mpr (fun j : ℕ =>
    ae_frequently_reversed_inner_ge hI (ε:=ε j) (by positivity))
  have hR : Tendsto (fun n : ℕ => 3/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
  filter_upwards [hI,hF] with ξ hξ hfreq
  intro a ha
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0<(2/Real.pi-a)/3 by linarith)
  have hε : 0<ε j := by positivity
  have hinner := hξ.eventually (eventually_ge_nhds (sub_lt_self (1/Real.pi) hε))
  have herror := hR.eventually (eventually_le_nhds hε)
  apply ((hfreq j).and_eventually (hinner.and herror)).mono
  rintro n ⟨hn,hi,he⟩
  rw [normalizedRootCount_inner_add_exterior]
  have hr := normalizedRootCount_reversePrefix_inner_le_exterior_add ξ n
  change ε j < _ at hj
  rw [show (2:ℝ)/Real.pi=2*(1/Real.pi) by ring] at hj
  linarith only [hn,hi,he,hr,hj]

theorem kac_total_extended_limsup_ge_of_frequently_ge
    {x : ℕ → ℝ} (h : ∀ a : ℝ, a<2/Real.pi → ∃ᶠ n in atTop, a≤x n) :
    ENNReal.ofReal (2/Real.pi) ≤ limsup (fun n => ENNReal.ofReal (x n)) atTop := by
  have ht : Tendsto (fun k : ℕ => 2/Real.pi-1/((k:ℝ)+1)) atTop (𝓝 (2/Real.pi)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  filter_upwards with k
  exact le_limsup_of_frequently_le ((h _ (sub_lt_self _ (by positivity))).mono
    (fun _ hn => ENNReal.ofReal_le_ofReal hn))

theorem kac_total_not_convergent_of_liminf_and_frequently_ge {x : ℕ → ℝ}
    (hlo : liminf x atTop=1/Real.pi)
    (h : ∀ a : ℝ, a<2/Real.pi → ∃ᶠ n in atTop, a≤x n) :
    ¬∃ c : ℝ, Tendsto x atTop (𝓝 c) := by
  rintro ⟨c,hc⟩
  have hc' := hc.liminf_eq
  rw [hlo] at hc'
  subst c
  have hp : 0<1/Real.pi := div_pos zero_lt_one Real.pi_pos
  have hlt : (1:ℝ)/Real.pi < 3/(2*Real.pi) := by
    have he : 3/(2*Real.pi)=3/2*(1/Real.pi) := by ring
    rw [he]
    linarith only [hp]
  have hgt : (3:ℝ)/(2*Real.pi)<2/Real.pi := by
    have he : 3/(2*Real.pi)=3/2*(1/Real.pi) := by ring
    rw [he,show (2:ℝ)/Real.pi=2*(1/Real.pi) by ring]
    linarith only [hp]
  exact (h _ hgt)
    ((hc.eventually (eventually_lt_nhds hlt)).mono (fun _ => not_le.mpr))

end KacLimitSet2611
