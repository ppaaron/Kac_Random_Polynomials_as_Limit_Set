import KacFiniteMomentLimitSet.LinearCoefficientJetSmallBox
import KacFiniteMomentLimitSet.UnitPhaseCoefficients

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def maskedPhaseLinearWeight {d : ℕ} (b : Fin d → ℕ → ℝ)
    (α : ℕ → ℝ) (J : Finset ℕ) (j : Fin d) (i : ℕ) : ℝ := by
  classical
  exact if i ∈ J then 0 else b j i * α i

theorem linearCoefficientJet_masked_phase_eq {d : ℕ} (b : Fin d → ℕ → ℝ)
    (α : ℕ → ℝ) (J D : Finset ℕ) (ξ : ℕ → ℝ) :
    linearCoefficientJet (maskedPhaseLinearWeight b α J) D ξ =
      linearCoefficientJet b (D \ J) (fun i => α i * ξ i) := by
  classical
  funext j
  change (∑ i ∈ D, maskedPhaseLinearWeight b α J j i * ξ i) = _
  have hSum : (∑ i ∈ D \ J, maskedPhaseLinearWeight b α J j i * ξ i) =
      ∑ i ∈ D, maskedPhaseLinearWeight b α J j i * ξ i := by
    apply Finset.sum_subset (Finset.sdiff_subset)
    intro i hiD hiNot
    have hiJ : i ∈ J := by
      by_contra hi
      exact hiNot (Finset.mem_sdiff.mpr ⟨hiD, hi⟩)
    simp only [maskedPhaseLinearWeight, if_pos hiJ, zero_mul]
  rw [← hSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [maskedPhaseLinearWeight, if_neg (Finset.mem_sdiff.mp hi).2]
  ring

end KacFiniteMomentLimitSet
