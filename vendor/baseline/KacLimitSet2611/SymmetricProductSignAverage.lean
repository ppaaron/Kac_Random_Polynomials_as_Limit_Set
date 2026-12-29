import KacLimitSet2611.UniformSignedSubsetConcentration
import Mathlib.Probability.Independence.InfinitePi

/-! For a product of symmetric real laws, averaging over all independent
sign choices preserves the probability of a short interval. -/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem measurePreserving_finset_sign_change {α : Type*} [DecidableEq α]
    (ν : α → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hsym : ∀ i, (ν i).map (fun x : ℝ => -x)=ν i) (U : Finset α) :
    MeasurePreserving (fun x : α → ℝ => fun i => if i∈U then x i else -x i)
      (Measure.infinitePi ν) (Measure.infinitePi ν) := by
  let μ := Measure.infinitePi ν
  let s (i : α) (x : ℝ) := if i∈U then x else -x
  let X (i : α) (x : α → ℝ) := s i (x i)
  have hs (i : α) : Measurable (s i) := by
    by_cases h : i∈U
    · simpa only [s,if_pos h] using (measurable_id : Measurable (id : ℝ → ℝ))
    · simpa only [s,if_neg h] using (measurable_id.neg : Measurable (fun x : ℝ => -x))
  have hm (i : α) : Measurable (X i) := (hs i).comp (measurable_pi_apply i)
  have hindep : iIndepFun X μ := iIndepFun_infinitePi (P:=ν) (X:=s) hs
  have hlaw (i : α) : μ.map (X i)=ν i := by
    change μ.map ((s i) ∘ (fun x : α → ℝ => x i))=ν i
    rw [←Measure.map_map (hs i) (measurable_pi_apply i),Measure.infinitePi_map_eval]
    by_cases h : i∈U
    · simp only [s,if_pos h,Measure.map_id']
    · simpa only [s,if_neg h] using hsym i
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  simpa only [hlaw] using (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hindep

theorem measureReal_signedSubsetSum_mem_Icc_eq {α : Type*} [Fintype α] [DecidableEq α]
    (ν : α → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hsym : ∀ i, (ν i).map (fun x : ℝ => -x)=ν i) (U : Finset α) (a b : ℝ) :
    (Measure.infinitePi ν).real {x | signedSubsetSum x U∈Icc a b} =
      (Measure.infinitePi ν).real {x | (∑ i : α,x i)∈Icc a b} := by
  let E : Set (α → ℝ) := {x | (∑ i : α,x i)∈Icc a b}
  have hE : MeasurableSet E := measurableSet_Icc.preimage
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  exact (measurePreserving_finset_sign_change ν hsym U).measureReal_preimage hE.nullMeasurableSet

theorem measureReal_symmetric_sum_eq_integral_signed_fraction
    {α : Type*} [Fintype α] [DecidableEq α] (ν : α → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (hsym : ∀ i, (ν i).map (fun x : ℝ => -x)=ν i) (a b : ℝ) :
    (Measure.infinitePi ν).real {x | (∑ i : α,x i)∈Icc a b} =
      ∫ x, (((Finset.univ : Finset (Finset α)).filter (fun U => signedSubsetSum x U∈Icc a b)).card:ℝ)/
        (2:ℝ)^(Fintype.card α) ∂Measure.infinitePi ν := by
  classical
  let μ := Measure.infinitePi ν
  let E (U : Finset α) : Set (α → ℝ) := {x | signedSubsetSum x U∈Icc a b}
  have hE (U : Finset α) : MeasurableSet (E U) := by
    apply measurableSet_Icc.preimage
    unfold signedSubsetSum
    apply Finset.measurable_sum
    intro i _
    by_cases h : i∈U
    · simpa only [if_pos h] using (measurable_pi_apply i : Measurable (fun x : α → ℝ => x i))
    · simpa only [if_neg h] using (measurable_pi_apply i : Measurable (fun x : α → ℝ => x i)).neg
  let F (U : Finset α) : (α → ℝ) → ℝ := (E U).indicator (fun _ => 1)
  have hF (U : Finset α) : Integrable (F U) μ := (integrable_const _).indicator (hE U)
  have hsum (x : α → ℝ) :
      (((Finset.univ : Finset (Finset α)).filter (fun U => signedSubsetSum x U∈Icc a b)).card:ℝ) =
        ∑ U : Finset α,F U x := by
    simp only [F,E,Set.indicator_apply,Set.mem_setOf_eq,Finset.card_eq_sum_ones,Nat.cast_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro U _
    split_ifs <;> norm_num
  have hint (U : Finset α) :
      (∫ x, F U x ∂μ) = μ.real {x | (∑ i : α,x i)∈Icc a b} := by
    rw [show F U=(E U).indicator (fun _ => (1:ℝ)) from rfl,integral_indicator (hE U)]
    rw [integral_const,smul_eq_mul,mul_one]
    simpa only [measureReal_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] using
      measureReal_signedSubsetSum_mem_Icc_eq ν hsym U a b
  simp_rw [hsum]
  rw [integral_div,integral_finset_sum _ (fun U _ => hF U)]
  simp only [hint,Finset.sum_const,Finset.card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  change _ = _ * (μ.real _) / _
  exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (2:ℝ)≠0))).symm

end KacLimitSet2611
