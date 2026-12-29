import KacLimitSet2611.KacOriginBandGoodJointTail
import KacLimitSet2611.FiniteSelectedCountJointTail

/-! The joint band bound gives a tail for the sum, uniformly over
all degree rows with the same marginal concentration gap. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def originBandTotalCount (ξ : ℕ → ℝ) (n : ℕ) (g : ℝ) (S : Finset ℕ) : ℕ :=
  ∑ r∈S,kacLogShortRootCount ξ n (originBandParameter g r)

def originBandGoodEvent {Ω : Type*} (ξ : ℕ → Ω → ℝ)
    (n : ℕ) (g : ℝ) (S : Finset ℕ) (h₀ T : ℕ) : Set Ω :=
  {ω | (∀ i≤n, |ξ i ω|≤(n:ℝ)+1 ∧ |ξ i ω|≤Real.exp (h₀:ℝ)) ∧
    ∀ r∈S, ∀ h∈Finset.Icc h₀ T,
      kacShortDerivativeGridGood (fun i => ξ i ω) n h (originBandParameter g r)}

set_option maxHeartbeats 1000000 in
theorem exists_originBand_totalCount_good_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a a₁ b r₀ p g L : ℝ} (ha₀ : 0 < a) (ha : a≤a₁) (hab : a₁ < b) (hb : b≤1/2)
    (hr₀ : 0 < r₀) (hp : 0 < p) (hp₁ : p≤1) (hL : 0 < L)
    (hg : 1 < g) (hg₁ : g ≤ 1+1/64) :
    ∃ R₀ : ℕ, ∃ H ≥ (1:ℝ), ∃ K > (0:ℝ),
      ∀ {ξ : ℕ → Ω → ℝ}, iIndepFun ξ μ → (∀ i,Measurable (ξ i)) →
      (∀ i z, (μ.map (ξ i)).real (Icc (z-r₀) (z+r₀))≤1-p) →
      ∀ (n : ℕ) (S : Finset ℕ) (h₀ T : ℕ), h₀≤T → T ≤ n →
      (∀ r∈S, R₀ ≤ r ∧ H+K*Real.log ((r:ℝ)+1)≤(h₀:ℝ)) →
      (∀ r∈S, ∀ h≤T,originBandUpperIndex g r (h:ℝ)≤n+1) →
      μ.real (originBandGoodEvent ξ n g S h₀ T ∩
        {ω | T+S.card*h₀≤originBandTotalCount (fun i => ξ i ω) n g S})≤
        ((T:ℝ)+1)^S.card*Real.exp (-(L*(T:ℝ))) := by
  obtain ⟨R₀,H,hH,K,hK,hJoint⟩ :=
    exists_shortRootCount_good_joint_exponential_tail (μ:=μ) ha₀ ha hab hb hr₀ hp hp₁ hL hg hg₁
  refine ⟨R₀,H,hH,K,hK,?_⟩
  intro ξ hi hm hν n S h₀ T hTT hTn hS hB
  let G := originBandGoodEvent ξ n g S h₀ T
  let X (r : ℕ) (ω : Ω) := kacLogShortRootCount (fun i => ξ i ω) n (originBandParameter g r)
  apply measureReal_sum_finset_count_ge_of_joint_threshold_bound hTT S X G hL.le
  intro z hz
  classical
  let h (r : ℕ) := if hr : r∈S then (z ⟨r,hr⟩).val else 0
  let R := S.filter (fun r => h r≠0)
  have hRS : R⊆S := Finset.filter_subset _ _
  have hh (r : ℕ) (hr : r∈S) : h r=(z ⟨r,hr⟩).val := by simp only [h,dif_pos hr]
  have hRT (r : ℕ) (hr : r∈R) : h r ≤ T := by
    rw [hh r (hRS hr)]
    exact Nat.lt_succ_iff.mp (z ⟨r,hRS hr⟩).isLt
  have hh₀ (r : ℕ) (hr : r∈R) : h₀ ≤ h r := by
    have hB := (Finset.mem_filter.mp hr).2
    obtain e | le := hz ⟨r,hRS hr⟩
    · exact (hB ((hh r (hRS hr)).trans (congrArg Fin.val e))).elim
    · simpa only [hh r (hRS hr)] using le
  have H := hJoint hi hm hν n R h
    (fun r hr => (hS r (hRS hr)).1)
    (fun r hr => (hS r (hRS hr)).2.trans (Nat.cast_le.mpr (hh₀ r hr)))
    (fun r hr => ⟨(hRT r hr).trans hTn,hB r (hRS hr) (h r) (hRT r hr)⟩)
  have hsum : (∑ r∈R,(h r:ℝ))=∑ r : S,((z r).val:ℝ) := by
    calc
      _ = ∑ r∈S,(h r:ℝ) := by
        unfold R
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        by_cases he : h r=0 <;> simp [he]
      _ = ∑ r : S,(h r:ℝ) := (Finset.sum_coe_sort S (fun r => (h r:ℝ))).symm
      _ = _ := Finset.sum_congr rfl (fun r _ => congrArg (fun k : ℕ => (k:ℝ)) (hh r r.property))
  rw [←hsum]
  refine (measureReal_mono ?_).trans H
  intro ω hω
  refine ⟨fun i hi => (hω.1.1 i hi).1,?_⟩
  intro r hr
  refine ⟨fun i hi => ((hω.1.1 i hi).2).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr (hh₀ r hr))),?_,?_⟩
  · rw [hh r (hRS hr)]
    exact hω.2 ⟨r,hRS hr⟩
  · exact hω.1.2 r (hRS hr) (h r) (Finset.mem_Icc.mpr ⟨hh₀ r hr,hRT r hr⟩)

end KacLimitSet2611

