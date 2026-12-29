import KacSecondMomentLimitSet.GaussianPositiveInterval
import KacLimitSet2611.GaussianCenteredProfile

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

def gaussianCountBand (a b lo hi T : ℝ) : Set (ℕ → ℝ) :=
  {g | lo*T ≤ (gaussianIntervalZeroCount a b g : ℝ) ∧ (gaussianIntervalZeroCount a b g : ℝ) ≤ hi*T}

theorem measurableSet_gaussianCountBand (a b lo hi T : ℝ) : MeasurableSet (gaussianCountBand a b lo hi T) := by
  have hCount : Measurable (fun g => (gaussianIntervalZeroCount a b g : ℝ)) :=
    Measurable.of_discrete.comp (measurable_gaussianIntervalZeroCount a b)
  exact (measurableSet_le measurable_const hCount).inter (measurableSet_le hCount measurable_const)

theorem gaussian_count_band_translate_probability {a b : ℝ} (hab : a < b) (c lo hi T : ℝ) :
    gaussianCoefficientMeasure.real (gaussianCountBand (a+c) (b+c) lo hi T) =
      gaussianCoefficientMeasure.real (gaussianCountBand a b lo hi T) := by
  let E : Set ℕ := {k | lo*T ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi*T}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hLaw := gaussianIntervalZeroCount_map_translate hab c
  have hProb : (gaussianCoefficientMeasure.map (gaussianIntervalZeroCount (a+c) (b+c))).real E =
      (gaussianCoefficientMeasure.map (gaussianIntervalZeroCount a b)).real E :=
    congrArg (fun μ : Measure ℕ => μ.real E) hLaw
  rw [map_measureReal_apply (measurable_gaussianIntervalZeroCount (a+c) (b+c)) hE,
    map_measureReal_apply (measurable_gaussianIntervalZeroCount a b) hE] at hProb
  exact hProb

theorem gaussian_count_band_length_probability {L : ℝ} (hL : 0 < L) (a lo hi T : ℝ) :
    gaussianCoefficientMeasure.real (gaussianCountBand a (a+L) lo hi T) =
      gaussianCoefficientMeasure.real (gaussianCountBand (-(L/2)) (L/2) lo hi T) := by
  convert gaussian_count_band_translate_probability (by linarith : -(L/2) < L/2) (a+L/2) lo hi T using 1 <;> congr 2 <;> ring

theorem gaussian_positive_interval_subset_count_band {L T ε : ℝ} (hε : 0 ≤ ε*T) (a : ℝ) :
    gaussianPositiveInterval a (a+L) ⊆ gaussianCountBand a (a+L) 0 ε T := by
  intro g hg
  change 0*T ≤ (gaussianIntervalZeroCount a (a+L) g : ℝ) ∧ (gaussianIntervalZeroCount a (a+L) g : ℝ) ≤ ε*T
  rw [hg.1, Nat.cast_zero, zero_mul]
  exact ⟨le_rfl,hε⟩

theorem eventually_gaussian_count_band_probability_lower {s c η δ : ℝ}
    (hs : 0 < s) (hTilt : deriv kacPressure s = c) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ a : ℝ,
      Real.exp (-(c*s-kacPressure s+s*η+δ)*L) ≤
        gaussianCoefficientMeasure.real (gaussianCountBand a (a+L) (c-η) (c+η) L) := by
  filter_upwards [eventually_gaussianCenteredProfile_measure_lower (by decide : 0 < 1) hs hTilt hη hδ,
    eventually_gt_atTop (0 : ℝ)] with L hLower hL
  intro a
  rw [gaussian_count_band_length_probability hL]
  apply hLower.trans (measureReal_mono ?_)
  intro g hg
  have hLast := hg.2 (⟨1,by decide⟩ : Fin (1+1))
  norm_num only [Fin.val_mk, Nat.cast_one, div_one, mul_one, one_mul] at hLast
  exact ⟨hLast,hg.1⟩

end KacSecondMomentLimitSet
