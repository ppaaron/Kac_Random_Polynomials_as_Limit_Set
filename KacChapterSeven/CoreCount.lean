import KacChapterSeven.JetLoss
import KacLimitSet2611.GaussianStationaryStrongLaw
import KacSecondMomentLimitSet.PowerPrefixQualitative

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

theorem forward_count_loss {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, gaussianCoefficientMeasure.real
      {g | (1/π+ε)*L n < (gaussianIntervalZeroCount 0 (L n) g:ℝ)} ≤ δ := by
  let A (n : ℕ) := {g | (1/π+ε)*L n < gaussianCenteredZeroCount (L n) g}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (measurable_gaussianCenteredZeroCount _)
  have hae : ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ᶠ n in atTop, g ∉ A n := by
    filter_upwards [ae_gaussianCenteredZeroCount_strong_law] with g hg
    filter_upwards [(hg.comp hL).eventually (ge_mem_nhds (by linarith only [he] :
      1/π < 1/π+ε)),hL.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact (div_le_iff₀ hn').mp hn |>.not_gt
  filter_upwards [(measureReal_tendsto_zero_of_ae_eventually_notMem hA hae).eventually
    (ge_mem_nhds hd),hL.eventually (eventually_gt_atTop 0)] with n hn hp
  let F := {i : ℕ | (1/π+ε)*L n < (i:ℝ)}
  have hF : MeasurableSet F := Set.to_countable F |>.measurableSet
  have hm := gaussianIntervalZeroCount_map_eq_length (show -(L n/2)<L n/2 by linarith)
  rw [show L n/2 - -(L n/2)=L n by ring] at hm
  change gaussianCoefficientMeasure.real (gaussianIntervalZeroCount 0 (L n) ⁻¹' F) ≤ δ
  unfold Measure.real
  rw [← Measure.map_apply (measurable_gaussianIntervalZeroCount _ _) hF,←hm,
    Measure.map_apply (measurable_gaussianIntervalZeroCount _ _) hF]
  exact hn

theorem gaussian_count_subset {a b L : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (g : Path) :
    gaussianIntervalZeroCount a b g ≤ gaussianIntervalZeroCount 0 L g := by
  apply ncard_le_ncard _ (gaussianRegularProcess_compact_zeros_finite g (Icc 0 L) isCompact_Icc)
  intro t ht
  exact ⟨⟨ha.trans ht.1.1,ht.1.2.trans hb⟩,ht.2⟩

end KacChapterSeven
