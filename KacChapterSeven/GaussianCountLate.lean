import KacChapterSeven.ExceptionalSets
import KacSecondMomentLimitSet.GaussianSignedCoreLaw
import KacSecondMomentLimitSet.SecondMomentInnerTolerance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

theorem measurable_lateVisit {Ω : Type*} [MeasurableSpace Ω] {D : ℕ → Set Ω}
    (h : ∀ b, MeasurableSet (D b)) (m : ℕ) : MeasurableSet (lateVisit D m) := by
  rw [show lateVisit D m = ⋃ b ≥ m, D b by ext x; simp [lateVisit]]
  exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => h b

theorem centralForward_measurable (ε : ℝ) (b : ℕ) : MeasurableSet (centralForward ε b) := by
  let A (n : ℕ) := {x : Path | ε * dyadicLogScale b <
    |signedPolynomialWindowCount x n (centralStart b) (centralEnd b) - (1/π)*dyadicLogScale b|}
  rw [show centralForward ε b = ⋃ n ∈ Finset.Ico (2^b) (2*2^b), A n by
    ext x; simp [centralForward,A]]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    ((measurable_signedPolynomialWindowCount n _ _).sub measurable_const).abs

def gaussianCentralCount (b : ℕ) (g : Path) : ℝ :=
  (gaussianIntervalZeroCount (centralStart b) (centralEnd b) (signedKacCoefficients 1 g) : ℝ) +
  (gaussianIntervalZeroCount (centralStart b) (centralEnd b) (signedKacCoefficients (-1) g) : ℝ)

theorem gaussianCentralCount_measurable (b : ℕ) : Measurable (gaussianCentralCount b) := by
  have h (σ : ℝ) (hσ : |σ| = 1) : Measurable (fun g =>
      (gaussianIntervalZeroCount (centralStart b) (centralEnd b) (signedKacCoefficients σ g) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp ((measurable_gaussianIntervalZeroCount (centralStart b)
      (centralEnd b)).comp (signedKacCoefficients_measurePreserving hσ).measurable)
  exact (h 1 (by norm_num)).add (h (-1) (by norm_num))

theorem gaussian_central_late {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ExceptOn gaussianCoefficientMeasure r fun g => ∀ b ≥ m,
      |gaussianCentralCount b g / dyadicLogScale b - 1/π| ≤ ε := by
  let D (b : ℕ) := {g : Path | ε < |gaussianCentralCount b g / dyadicLogScale b - 1/π|}
  have hm (b : ℕ) : MeasurableSet (D b) := measurableSet_lt measurable_const
    (((gaussianCentralCount_measurable b).div_const _).sub measurable_const).abs
  have hlim := measureReal_tendsto_zero_of_ae_eventually_notMem
    (P := gaussianCoefficientMeasure) (measurable_lateVisit hm) (by
      filter_upwards [gaussian_signed_core_count_law_ae] with g hg
      have ht : Tendsto (fun b => gaussianCentralCount b g / dyadicLogScale b) atTop
          (𝓝 (1 / π)) := hg
      obtain ⟨B,hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) ε he)
      filter_upwards [eventually_ge_atTop B] with m hmb
      rintro ⟨b,hb,hbad⟩
      exact (not_lt_of_ge (show |gaussianCentralCount b g / dyadicLogScale b - 1/π| ≤ ε by
        simpa only [Real.dist_eq] using (hB b (hmb.trans hb)).le)) hbad)
  filter_upwards [hlim.eventually (eventually_le_nhds hr)] with m hm'
  exact ⟨lateVisit D m,hm',fun g hg b hb => le_of_not_gt fun h => hg ⟨b,hb,h⟩⟩

end KacChapterSeven
