import KacFiniteMomentLimitSet.SparseComplexInterpolation
import KacFiniteMomentLimitSet.AnalyticTubeRealC1
import KacFiniteMomentLimitSet.SparseEulerFiltering

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sparse_small_forward_tube {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ)
    {a l r M : ℝ} (ha : 2 ≤ a) (hr : r ≤ 1 / 1000) (hM : 0 ≤ M)
    (hSmall : ∀ u ∈ Icc a (a + l + 2), |sparseTanhProfile c n u| ≤ M) :
    AnalyticOnNhd ℂ (sparseComplexTanhProfile c n) (closedRealTube a (a + l) r) ∧
      ∀ z ∈ closedRealTube a (a + l) r, ‖sparseComplexTanhProfile c n z‖ ≤
        sparseComplexInterpolationConstant k * M := by
  have hBound (z : ℂ) (hz : z ∈ closedRealTube a (a + l) r) :
      ‖sparseComplexTanhProfile c n z‖ ≤ sparseComplexInterpolationConstant k * M := by
    obtain ⟨u, hu, hzu⟩ := hz
    exact sparse_complex_one_sided_interpolation c n (ha.trans hu.1) hM
      (fun v hv => hSmall v ⟨hu.1.trans hv.1, by linarith only [hv.2, hu.2]⟩) (hzu.trans hr)
  refine ⟨?_, hBound⟩
  intro z hz
  obtain ⟨u, hu, hzu⟩ := hz
  have hGeom := complex_disk_real_geometry (ha.trans hu.1) (hzu.trans (hr.trans (by norm_num)))
  exact sparseComplexTanhProfile_analytic c n (complex_cosh_strip_ne_zero hGeom.1 hGeom.2.1)

theorem eventually_sparse_small_tube_perturbation (k : ℕ) {κ c₀ r ρ : ℝ}
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hr : r ≤ 1 / 1000) (hrρ : r ≤ ρ) :
    ∀ᶠ T : ℝ in atTop, ∀ c : Fin k → ℝ, ∀ n : Fin k → ℕ, ∀ a l : ℝ, 2 ≤ a →
      (∀ u ∈ Icc a (a + l + 2), |sparseTanhProfile c n u| ≤ Real.exp (-2 * c₀ * T ^ κ)) →
      ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a (a + l) ρ) →
        (∀ z ∈ closedRealTube a (a + l) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
        AnalyticOnNhd ℂ (sparseComplexTanhProfile c n + H) (closedRealTube a (a + l) r) ∧
          ∀ z ∈ closedRealTube a (a + l) r,
            ‖(sparseComplexTanhProfile c n + H) z‖ ≤ Real.exp (-(c₀ / 2) * T ^ κ) := by
  have hC := sparseComplexInterpolationConstant_nonneg k
  filter_upwards [eventually_stretched_exponential_absorb hκ hc₀ (sparseComplexInterpolationConstant k + 1),
    eventually_ge_atTop (1 : ℝ)] with T hAbsorb hT
  intro c n a l ha hSmall H hH hBound
  obtain ⟨hSparseA, hSparseB⟩ := sparse_small_forward_tube c n ha hr (Real.exp_pos _).le hSmall
  have hTube : closedRealTube a (a + l) r ⊆ closedRealTube a (a + l) ρ := by
    rintro z ⟨u, hu, hz⟩
    exact ⟨u, hu, hz.trans hrρ⟩
  refine ⟨hSparseA.add (hH.mono hTube), ?_⟩
  intro z hz
  have hExp : Real.exp (-2 * c₀ * T ^ κ) ≤ Real.exp (-c₀ * T ^ κ) := Real.exp_le_exp.mpr (by
    have hp := Real.rpow_nonneg (zero_le_one.trans hT) κ
    nlinarith only [mul_nonneg hc₀.le hp])
  calc
    _ ≤ ‖sparseComplexTanhProfile c n z‖ + ‖H z‖ := norm_add_le _ _
    _ ≤ sparseComplexInterpolationConstant k * Real.exp (-2 * c₀ * T ^ κ) + Real.exp (-c₀ * T ^ κ) :=
      add_le_add (hSparseB z hz) (hBound z (hTube hz))
    _ ≤ (sparseComplexInterpolationConstant k + 1) * Real.exp (-c₀ * T ^ κ) := by
      have h := mul_le_mul_of_nonneg_left hExp hC
      nlinarith only [h]
    _ ≤ _ := hAbsorb.le

end KacFiniteMomentLimitSet
