import KacLimitSet2611.KacOriginJetSmallBox
import KacLimitSet2611.IndependentSectionProbability

/-! Lower coefficients only translate the logarithmic jet built from a
fresh coefficient block. The bound is uniform in that translation. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_logJet_inter_le_of_disjoint_section
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    (B D F : Finset ℕ) (hBD : Disjoint B D)
    {d q : ℕ} (t ε C : ℝ) (hC : 0≤C)
    (A : Set (B → ℝ)) (hA : MeasurableSet A)
    (hTail : ∀ z : Fin d → ℝ,
      μ.real {ω | ∀ j, |kacNormalizedLogJet t q F D (fun i => ξ i ω) j-z j|≤ε} ≤ C) :
    μ.real {ω | (fun i : B => ξ i ω) ∈ A ∧
      ∀ j : Fin d, |kacNormalizedLogJet t q F (B∪D) (fun i => ξ i ω) j|≤ε} ≤
    C*μ.real {ω | (fun i : B => ξ i ω)∈A} := by
  let X (ω : Ω) (i : B) := ξ i ω
  let Y (ω : Ω) (i : D) := ξ i ω
  let s (j : Fin d) (i : ℕ) :=
    kacLogDerivativeWeight t (q+j.val) i/kacLogDerivativeScale F t (q+j.val)
  let L (x : B → ℝ) (j : Fin d) := ∑ i : B,s j i*x i
  let R (y : D → ℝ) (j : Fin d) := ∑ i : D,s j i*y i
  let E : Set ((B → ℝ)×(D → ℝ)) := {u | ∀ j : Fin d,|L u.1 j+R u.2 j|≤ε}
  have hX : Measurable X := measurable_pi_iff.mpr (fun i => hm i)
  have hY : Measurable Y := measurable_pi_iff.mpr (fun i => hm i)
  have hL (j : Fin d) : Measurable (fun x => L x j) := by
    apply Finset.measurable_sum
    intro i _
    have h : Measurable (fun x : B → ℝ => x i) := measurable_pi_apply i
    exact h.const_mul _
  have hR (j : Fin d) : Measurable (fun y => R y j) := by
    apply Finset.measurable_sum
    intro i _
    have h : Measurable (fun y : D → ℝ => y i) := measurable_pi_apply i
    exact h.const_mul _
  have hE : MeasurableSet E := by
    have he : E=(⋂ j : Fin d, {u : (B → ℝ)×(D → ℝ) | |L u.1 j+R u.2 j|≤ε}) := by
      ext u
      simp only [E,Set.mem_iInter,Set.mem_setOf_eq]
    rw [he]
    exact MeasurableSet.iInter (fun j => measurableSet_le
      (((hL j).comp measurable_fst).add ((hR j).comp measurable_snd)).abs measurable_const)
  have hLsum (ω : Ω) (j : Fin d) : L (X ω) j =
      kacNormalizedLogJet t q F B (fun i => ξ i ω) j :=
    Finset.sum_coe_sort B (fun i => s j i*ξ i ω)
  have hRsum (ω : Ω) (j : Fin d) : R (Y ω) j =
      kacNormalizedLogJet t q F D (fun i => ξ i ω) j :=
    Finset.sum_coe_sort D (fun i => s j i*ξ i ω)
  have hsum (ω : Ω) (j : Fin d) :
      kacNormalizedLogJet t q F (B∪D) (fun i => ξ i ω) j = L (X ω) j+R (Y ω) j := by
    rw [hLsum,hRsum]
    exact Finset.sum_union hBD
  have hXY : IndepFun X Y μ := iIndepFun.indepFun_finset B D hBD hξ hm
  have hSec (x : B → ℝ) (_ : x∈A) : (μ.map Y).real (Prod.mk x ⁻¹' E)≤C := by
    have hv : Measurable (Prod.mk x : (D → ℝ) → (B → ℝ)×(D → ℝ)) :=
      measurable_const.prodMk measurable_id
    rw [map_measureReal_apply hY (hE.preimage hv)]
    have he : Y ⁻¹'(Prod.mk x⁻¹' E) =
        {ω | ∀ j, |kacNormalizedLogJet t q F D (fun i => ξ i ω) j-(-L x j)|≤ε} := by
      ext ω
      change (∀ j,|L x j+R (Y ω) j|≤ε) ↔ _
      simp only [Set.mem_setOf_eq,hRsum,sub_neg_eq_add,add_comm (L x _)]
    rw [he]
    exact hTail (fun j => -L x j)
  have he : {ω | X ω∈A ∧
      ∀ j : Fin d,|kacNormalizedLogJet t q F (B∪D) (fun i => ξ i ω) j|≤ε} =
      {ω | X ω∈A ∧ (X ω,Y ω)∈E} := by
    ext ω
    simp only [Set.mem_setOf_eq,hsum,E]
  change μ.real {ω | X ω∈A ∧
    ∀ j : Fin d,|kacNormalizedLogJet t q F (B∪D) (fun i => ξ i ω) j|≤ε} ≤
    C*μ.real (X ⁻¹' A)
  rw [he]
  exact measureReal_joint_inter_le_of_indepFun_section hX hY hXY A E hA hE hC hSec

end KacLimitSet2611

