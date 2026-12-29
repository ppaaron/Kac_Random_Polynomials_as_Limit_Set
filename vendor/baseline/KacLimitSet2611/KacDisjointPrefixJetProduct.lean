import KacLimitSet2611.KacLogJetIndependentSection
import KacLimitSet2611.OrderedPrefixProbabilityProduct

/-! The fresh-block concentration estimates multiply on ordered
disjoint coefficient windows. No independence between full jets is used. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_iInter_prefix_jets_le_prod
    {Ω ι : Type*} [LinearOrder ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    (R : Finset ι) (lo hi : ι → ℕ) (hlo : ∀ r∈R,lo r≤hi r)
    (hOrd : ∀ r∈R,∀ s∈R,r < s → hi r≤lo s)
    (F : ι → Finset ℕ) (d q : ι → ℕ) (t ε C : ι → ℝ) (hC : ∀ r,0≤C r)
    (hTail : ∀ r∈R, ∀ z : Fin (d r) → ℝ,
      μ.real {ω | ∀ j, |kacNormalizedLogJet (t r) (q r) (F r) (Finset.Ico (lo r) (hi r))
        (fun i => ξ i ω) j-z j|≤ε r} ≤ C r) :
    μ.real (⋂ r∈R,{ω | ∀ j : Fin (d r), |kacNormalizedLogJet (t r) (q r) (F r)
        (Finset.range (hi r)) (fun i => ξ i ω) j|≤ε r}) ≤
      ∏ r∈R,C r := by
  let B (r : ι) := Finset.range (hi r)
  let w (r : ι) (j : Fin (d r)) (i : ℕ) :=
    kacLogDerivativeWeight (t r) (q r+j.val) i/kacLogDerivativeScale (F r) (t r) (q r+j.val)
  let V (r : ι) (x : B r → ℝ) (j : Fin (d r)) := ∑ i : B r,w r j i*x i
  let E (r : ι) : Set (B r → ℝ) := {x | ∀ j, |V r x j|≤ε r}
  have hE (r : ι) : MeasurableSet (E r) := by
    have he : E r=(⋂ j : Fin (d r),{x : B r → ℝ | |V r x j|≤ε r}) := by
      ext x
      simp only [E,Set.mem_iInter,Set.mem_setOf_eq]
    rw [he]
    refine MeasurableSet.iInter (fun j => measurableSet_le ?_ measurable_const)
    apply Measurable.abs
    apply Finset.measurable_sum
    intro i _
    have h : Measurable (fun x : B r → ℝ => x i) := measurable_pi_apply i
    exact h.const_mul _
  have he (r : ι) :
      (fun ω (i : B r) => ξ i ω) ⁻¹' E r =
      {ω | ∀ j : Fin (d r), |kacNormalizedLogJet (t r) (q r) (F r) (B r)
        (fun i => ξ i ω) j|≤ε r} := by
    ext ω
    have hEval (j : Fin (d r)) : V r (fun (i : B r) => ξ i ω) j =
        kacNormalizedLogJet (t r) (q r) (F r) (B r) (fun i => ξ i ω) j :=
      Finset.sum_coe_sort (B r) (fun i => w r j i*ξ i ω)
    simp only [Set.mem_preimage,Set.mem_setOf_eq,E,hEval]
  have hEq : (⋂ r∈R,{ω | ∀ j : Fin (d r), |kacNormalizedLogJet (t r) (q r) (F r) (B r)
      (fun i => ξ i ω) j|≤ε r})=(⋂ r∈R,(fun ω (i : B r) => ξ i ω) ⁻¹' E r) := by
    simp_rw [he]
  rw [hEq]
  apply measureReal_iInter_prefix_events_le_prod ξ R lo hi E hE C hC hOrd
  intro r hr A hA
  let B₀ := Finset.range (lo r)
  let D₀ := Finset.Ico (lo r) (hi r)
  have hD : Disjoint B₀ D₀ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    exact (not_lt_of_ge (Finset.mem_Ico.mp hi₁).1) (Finset.mem_range.mp hi₀)
  have hUnion : B₀∪D₀=B r := by
    ext i
    simp only [B₀,D₀,B,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    have h := hlo r hr
    omega
  have hh := measureReal_logJet_inter_le_of_disjoint_section hξ hm B₀ D₀ (F r)
    hD (t r) (ε r) (C r) (hC r) A hA (hTail r hr)
  rw [hUnion] at hh
  rw [he]
  exact hh

end KacLimitSet2611

