import KacFiniteMomentLimitSet.LinearCoefficientJetSmallBox
import KacLimitSet2611.IndependentSectionProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1000000 in
theorem measureReal_linearJet_inter_le_of_disjoint_section
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (B D : Finset ℕ) (hBD : Disjoint B D) {d : ℕ} (b : Fin d → ℕ → ℝ)
    (ε C : ℝ) (hC : 0 ≤ C) (A : Set (B → ℝ)) (hA : MeasurableSet A)
    (hTail : ∀ z : Fin d → ℝ,
      μ.real {ω | ∀ j, |linearCoefficientJet b D (fun i => ξ i ω) j - z j| ≤ ε} ≤ C)
    (a : Fin d → ℝ) :
    μ.real {ω | (fun i : B => ξ i ω) ∈ A ∧
      ∀ j : Fin d, |linearCoefficientJet b (B ∪ D) (fun i => ξ i ω) j - a j| ≤ ε} ≤
      C * μ.real {ω | (fun i : B => ξ i ω) ∈ A} := by
  let X (ω : Ω) (i : B) := ξ i ω
  let Y (ω : Ω) (i : D) := ξ i ω
  let L (x : B → ℝ) (j : Fin d) := ∑ i : B, b j i * x i
  let R (y : D → ℝ) (j : Fin d) := ∑ i : D, b j i * y i
  let E : Set ((B → ℝ) × (D → ℝ)) := {u | ∀ j : Fin d, |L u.1 j + R u.2 j - a j| ≤ ε}
  have hX : Measurable X := measurable_pi_iff.mpr (fun i => hm i)
  have hY : Measurable Y := measurable_pi_iff.mpr (fun i => hm i)
  have hL (j : Fin d) : Measurable (fun x => L x j) := by dsimp only [L]; fun_prop
  have hR (j : Fin d) : Measurable (fun y => R y j) := by dsimp only [R]; fun_prop
  have hE : MeasurableSet E := by
    have he : E = ⋂ j : Fin d, {u : (B → ℝ) × (D → ℝ) | |L u.1 j + R u.2 j - a j| ≤ ε} := by
      ext u
      simp only [E, Set.mem_iInter, Set.mem_setOf_eq]
    rw [he]
    exact MeasurableSet.iInter (fun j => measurableSet_le
      ((((hL j).comp measurable_fst).add ((hR j).comp measurable_snd)).sub_const (a j)).abs measurable_const)
  have hLsum (ω : Ω) (j : Fin d) : L (X ω) j = linearCoefficientJet b B (fun i => ξ i ω) j :=
    Finset.sum_coe_sort B (fun i => b j i * ξ i ω)
  have hRsum (ω : Ω) (j : Fin d) : R (Y ω) j = linearCoefficientJet b D (fun i => ξ i ω) j :=
    Finset.sum_coe_sort D (fun i => b j i * ξ i ω)
  have hSum (ω : Ω) (j : Fin d) :
      linearCoefficientJet b (B ∪ D) (fun i => ξ i ω) j = L (X ω) j + R (Y ω) j := by
    rw [hLsum, hRsum]
    exact Finset.sum_union hBD
  have hXY : IndepFun X Y μ := iIndepFun.indepFun_finset B D hBD hξ hm
  have hSection (x : B → ℝ) (_ : x ∈ A) : (μ.map Y).real (Prod.mk x ⁻¹' E) ≤ C := by
    have hMeas : Measurable (Prod.mk x : (D → ℝ) → (B → ℝ) × (D → ℝ)) := measurable_const.prodMk measurable_id
    rw [map_measureReal_apply hY (hE.preimage hMeas)]
    have hExpr (ω : Ω) (j : Fin d) : L x j + R (Y ω) j - a j =
        linearCoefficientJet b D (fun i => ξ i ω) j - (a j - L x j) := by rw [hRsum]; ring
    have he : Y ⁻¹' (Prod.mk x ⁻¹' E) =
        {ω | ∀ j, |linearCoefficientJet b D (fun i => ξ i ω) j - (a j - L x j)| ≤ ε} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_setOf_eq, E, hExpr]
    rw [he]
    exact hTail (fun j => a j - L x j)
  have he : {ω | X ω ∈ A ∧ ∀ j : Fin d,
      |linearCoefficientJet b (B ∪ D) (fun i => ξ i ω) j - a j| ≤ ε} =
      {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ E} := by
    ext ω
    simp only [Set.mem_setOf_eq, hSum, E]
  change μ.real {ω | X ω ∈ A ∧ ∀ j : Fin d,
    |linearCoefficientJet b (B ∪ D) (fun i => ξ i ω) j - a j| ≤ ε} ≤ C * μ.real (X ⁻¹' A)
  rw [he]
  exact measureReal_joint_inter_le_of_indepFun_section hX hY hXY A E hA hE hC hSection

end KacFiniteMomentLimitSet
