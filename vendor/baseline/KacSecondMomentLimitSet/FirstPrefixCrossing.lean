import KacLimitSet2611.IidTail
import KacLimitSet2611.LindleyTransition

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def realPrefixSum {Ω : Type*} (X : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range j, X i ω

def firstRealPrefixCrossing {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (j : ℕ) : Set Ω :=
  {ω | t ≤ |realPrefixSum X j ω| ∧ ∀ k < j, |realPrefixSum X k ω| < t}

theorem measurable_realPrefixSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (j : ℕ) : Measurable (realPrefixSum X j) :=
  Finset.measurable_sum _ (fun i _ => hX i)

theorem measurableSet_firstRealPrefixCrossing {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (t : ℝ) (j : ℕ) : MeasurableSet (firstRealPrefixCrossing X t j) := by
  have hEq : firstRealPrefixCrossing X t j = {ω | t ≤ |realPrefixSum X j ω|} ∩
      ⋂ k, ⋂ (_ : k < j), {ω | |realPrefixSum X k ω| < t} := by
    ext ω
    simp [firstRealPrefixCrossing]
  rw [hEq]
  exact (measurableSet_le measurable_const (measurable_realPrefixSum hX j).abs).inter
    (MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (measurable_realPrefixSum hX k).abs measurable_const)))

theorem first_real_prefix_crossing_unique {Ω : Type*} {X : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω} {i j : ℕ}
    (hi : ω ∈ firstRealPrefixCrossing X t i) (hj : ω ∈ firstRealPrefixCrossing X t j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((not_lt_of_ge hi.1) (hj.2 i h)).elim
  · exact h
  · exact ((not_lt_of_ge hj.1) (hi.2 j h)).elim

theorem first_real_prefix_crossing_tail_probability_product
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (t : ℝ) (j m : ℕ) {G : Set ℝ} (hG : MeasurableSet G) :
    P.real (firstRealPrefixCrossing X t j ∩ {ω | realPrefixSum (fun i => X (j+i)) m ω ∈ G}) =
      P.real (firstRealPrefixCrossing X t j)*P.real {ω | realPrefixSum (fun i => X (j+i)) m ω ∈ G} := by
  let U (ω : Ω) (i : Fin j) := X i.val ω
  let V (ω : Ω) (i : ℕ) := X (j+i) ω
  let W (i : ℕ) (x : Fin j → ℝ) := extendFiniteCoefficients x i
  let C := firstRealPrefixCrossing W t j
  let D : Set (ℕ → ℝ) := {x | (∑ i ∈ range m, x i) ∈ G}
  have hW (i : ℕ) : Measurable (W i) := measurable_extendFiniteCoefficients j i
  have hC : MeasurableSet C := measurableSet_firstRealPrefixCrossing hW t j
  have hD : MeasurableSet D := hG.preimage (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have hSum (ω : Ω) (k : ℕ) (hk : k ≤ j) : realPrefixSum W k (U ω) = realPrefixSum X k ω := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j := (mem_range.mp hi).trans_le hk
    simp only [W,U,extendFiniteCoefficients,dif_pos hij]
  have hPre : U ⁻¹' C = firstRealPrefixCrossing X t j := by
    ext ω
    change (t ≤ |realPrefixSum W j (U ω)| ∧ ∀ k < j, |realPrefixSum W k (U ω)| < t) ↔ _
    rw [hSum ω j le_rfl]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁,fun k hk => (hSum ω k hk.le) ▸ h₂ k hk⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁,fun k hk => (hSum ω k hk.le).symm ▸ h₂ k hk⟩
  have hPreD : V ⁻¹' D = {ω | realPrefixSum (fun i => X (j+i)) m ω ∈ G} := rfl
  have h := congrArg ENNReal.toReal ((indep_iid_prefix_tail hX hInd j).measure_inter_preimage_eq_mul C D hC hD)
  simp only [ENNReal.toReal_mul] at h
  change P.real ((U ⁻¹' C) ∩ (V ⁻¹' D)) = P.real (U ⁻¹' C)*P.real (V ⁻¹' D) at h
  rwa [hPre,hPreD] at h

end KacSecondMomentLimitSet
