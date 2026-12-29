import KacFiniteMomentLimitSet.ReferenceWindowGeometry
import KacFiniteMomentLimitSet.GaussianSignedSublinearAE
import KacFiniteMomentLimitSet.GaussianWindowDifference

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_reference_core_error_one_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℤ → ℝ) (hG : ∀ b, MeasurePreserving (G b) P gaussianBilateralMeasure)
    (q : ℝ → ℕ) (hOne : ∀ T, 1 ≤ q T) (hTop : Tendsto q atTop atTop) :
    ∀ᵐ ω ∂P, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ (n : ℕ), n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b) →
      |(gaussianDegreeExteriorZeroCount n (kacMainWindowStart (15 / 16) n)
          (gaussianFiniteCoreEndpoint n) (G b ω) : ℝ) -
        gaussianSignedCoreCount (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
          (sparseCoreRight (dyadicLogScale b)) n (G b ω)| ≤ ρ * dyadicLogScale b := by
  have hLeft := gaussian_signed_sublinear_window_one_event G hG (fun _ => 0)
    (fun b => transferLeftEdge q (dyadicLogScale b))
    (by simpa only [sub_zero] using (transferLeftEdge_tendsto q).comp dyadicLogScale_tendsto)
    (by simpa only [sub_zero] using (transferLeftEdge_div_tendsto_zero q hOne hTop).comp dyadicLogScale_tendsto)
  have hRight := gaussian_signed_sublinear_window_one_event G hG
    (fun b => sparseCoreRight (dyadicLogScale b)) (fun b => transferRightEdge (dyadicLogScale b))
    (transferRightEdge_length_tendsto.comp dyadicLogScale_tendsto)
    (transferRightEdge_length_div_tendsto_zero.comp dyadicLogScale_tendsto)
  have hEqual := ae_all_iff.mpr (fun b => (hG b).quasiMeasurePreserving.ae gaussianSignedCoreCount_eq_exterior_ae)
  filter_upwards [hLeft, hRight, hEqual] with ω hLeft hRight hEqual
  intro ρ hρ
  filter_upwards [hLeft (ρ / 2) (half_pos hρ), hRight (ρ / 2) (half_pos hρ),
    eventually_reference_window_edge_geometry q] with b hLeft hRight hGeometry
  intro n hn
  obtain ⟨hPos, hOldLeft, hNewLeft, hOldRightLo, hOldRightHi, hNewRightHi⟩ := hGeometry n hn
  have hDiff := abs_gaussianSignedCoreCount_sub_le_edges (G b ω) n hPos.le
    (sparseCoreLeft_nonneg _ _) hOldLeft hNewLeft hOldRightLo le_rfl hOldRightHi hNewRightHi
  rw [hEqual b n _ _ hPos] at hDiff
  have hL := hLeft n (Finset.mem_Ico.mp hn).2
  have hR := hRight n (Finset.mem_Ico.mp hn).2
  exact hDiff.trans (by linarith only [hL, hR])

end KacFiniteMomentLimitSet
