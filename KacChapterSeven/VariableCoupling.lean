import KacChapterSeven.VariableQuantile
import KacLimitSet2611.ExactFiniteQuantileBlocks
import KacLimitSet2611.FiniteBlockErrorMoments

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem variable_coupling :
    ∃ A > (0:ℝ), ∀ᶠ u : ℝ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => |x| ^ (2 + (1:ℝ))) ν →
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      ∀ d > (0 : ℕ),
      ((∫ x : ℝ, |x| ^ (2 + (1:ℝ)) ∂ν) +
        ∫ x : ℝ, |x| ^ (2 + (1:ℝ)) ∂gaussianReal 0 1) * (d:ℝ)^(-(1:ℝ)/2) ≤
        (Real.exp (-u))^4 →
      ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
        IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) ∧
        P.map Prod.snd = standardGaussianFinProduct d ∧
        MemLp finiteBlockTotalError 2 P ∧ (∫ z, finiteBlockTotalError z ∂P) = 0 ∧
        (∫ z, (finiteBlockTotalError z) ^ 2 ∂P) ≤ (d:ℝ) * (A * Real.exp (-u/32)) := by
  obtain ⟨D,hD,hcdf⟩ := variable_moment_cdf
  obtain ⟨A,hA,hq⟩ := variable_quantile hD
  refine ⟨A,hA,?_⟩
  filter_upwards [hq,eventually_ge_atTop 0] with u hu hu₀
  intro ν _ hi hm hs d hd hscale
  obtain ⟨P,hP,hf,hg,he⟩ :=
    exists_iid_gaussian_finiteBlock_quantile_coupling (ν := ν) hd
  have hMom := finiteBlockTotalError_moments hd hm hs hf hg
  refine ⟨P,hP,hf,hg,hMom.1,hMom.2.1,?_⟩
  rw [hMom.2.2,he]
  exact mul_le_mul_of_nonneg_left (hu ν hm hs d hd (hcdf ν hi hm hs d hd _
    ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩ hscale)) (by positivity)

end KacChapterSeven
