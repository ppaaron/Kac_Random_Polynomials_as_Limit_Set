import KacFiniteMomentLimitSet.FilteredLargeDiskTail
import KacFiniteMomentLimitSet.GaussianOneFilter
import KacFiniteMomentLimitSet.RealTubeCells
import KacFiniteMomentLimitSet.MeasurableAeException

set_option autoImplicit false

open MeasureTheory Set Filter Polynomial KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_real_interval_sup_tail {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, 2 ≤ a → a ≤ b → b - a ≤ C * (1 + T) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ Real.exp (-D * T) ∧
        ∀ sample ∉ E, ∀ u ∈ Icc a b, |gaussianRegularProcess u sample| ≤ Real.exp (T ^ β) := by
  classical
  obtain ⟨r, hr, _, hDisks⟩ := filteredGaussian_complex_disk_family_large_tail 0
  let l : ℝ := r / 4
  have hl : 0 < l := by dsimp only [l]; positivity
  let G : ℝ := C / l + 1
  have hG : 0 < G := by dsimp only [G]; positivity
  obtain ⟨E₀, hE₀, hNull, hPath⟩ := measurable_exception_of_ae filteredGaussianProcess_one_ae_path
  have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by
    change (gaussianCoefficientMeasure E₀).toReal = 0
    rw [hNull, ENNReal.toReal_zero]
  filter_upwards [hDisks β G hβ hG D, eventually_ge_atTop (1 : ℝ)] with T hDisks hT
  intro a b ha hab hLength
  let N := realIntervalCellCount a b l
  have hN : (N : ℝ) ≤ G * (1 + T) :=
    realIntervalCellCount_scaled_upper hab hl (zero_le_one.trans hT) hLength
  let u (i : Fin N) := realIntervalCellLeft a l i.val
  have hu (i : Fin N) : 2 ≤ u i := ha.trans (realIntervalCellLeft_mem hab hl i).1
  let bad : Set (ℕ → ℝ) := {sample | ∃ i : Fin N, ∃ z : ℂ,
    ‖z - (u i : ℂ)‖ ≤ r / 2 ∧ Real.exp (T ^ β) < ‖filteredGaussianComplexProcess 1 sample z‖}
  have hProb : gaussianCoefficientMeasure.real bad ≤ Real.exp (-D * T) :=
    hDisks N hN (fun _ => 1) (fun _ => one_ne_zero) (fun _ => by simp) u hu
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset gaussianCoefficientMeasure bad
  have hProbE : gaussianCoefficientMeasure.real E ≤ Real.exp (-D * T) := by
    change (gaussianCoefficientMeasure E).toReal ≤ _
    rw [hMeasure]
    exact hProb
  refine ⟨E ∪ E₀, hMeas.union hE₀, ?_, ?_⟩
  · exact (measureReal_union_le E E₀).trans (by simpa only [hNullReal, add_zero] using hProbE)
  · intro sample hSample v hv
    have hs : sample ∉ bad := fun h => hSample (Or.inl (hSub h))
    have hs₀ : sample ∉ E₀ := fun h => hSample (Or.inr h)
    obtain ⟨i, hi⟩ := realIntervalCells_cover hab hl hv
    have hDist : ‖(v : ℂ) - (u i : ℂ)‖ ≤ r / 2 := by
      have h := real_points_same_cell_distance hi ⟨le_rfl, le_add_of_nonneg_right hl.le⟩
      exact h.trans (by dsimp only [l]; linarith only [hr])
    apply le_of_not_gt
    intro hLarge
    apply hs
    refine ⟨i, (v : ℂ), hDist, ?_⟩
    simpa only [filteredGaussianComplexProcess_ofReal, hPath sample hs₀ v,
      Complex.norm_real, Real.norm_eq_abs] using hLarge

end KacFiniteMomentLimitSet
