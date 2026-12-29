import KacLimitSet2611.PartialWeightedSubsetConcentration
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Finset.SymmDiff

/-! The effective-count estimate holds for independent uniform signs,
including when the original signed magnitudes have either sign. -/
open Finset MeasureTheory Set
open scoped BigOperators symmDiff

namespace KacLimitSet2611

noncomputable def signedSubsetSum {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ℝ) (U : Finset α) : ℝ :=
  ∑ i : α, if i∈U then x i else -x i

private theorem signedSubsetSum_eq_neg_total_add
    {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (U : Finset α) :
    signedSubsetSum x U = -(∑ i : α,x i)+(∑ i ∈ U,2*x i) := by
  unfold signedSubsetSum
  calc
    _ = ∑ i : α, (-x i+(if i∈U then 2*x i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.sum_filter]
      congr 1
      simp

private theorem signedSubsetSum_abs_symmDiff
    {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (U : Finset α) :
    signedSubsetSum x U = signedSubsetSum (fun i => |x i|)
      (U ∆ ((Finset.univ : Finset α).filter (fun i => x i < 0))) := by
  unfold signedSubsetSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i∈U <;> by_cases hn : x i < 0
  · simp [Finset.mem_symmDiff,h,hn,abs_of_neg hn]
  · simp [Finset.mem_symmDiff,h,hn,abs_of_nonneg (le_of_not_gt hn)]
  · simp [Finset.mem_symmDiff,h,hn,abs_of_neg hn]
  · simp [Finset.mem_symmDiff,h,hn,abs_of_nonneg (le_of_not_gt hn)]

theorem normalized_card_signedSubsetSum_sq_le
    {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (S : Finset α)
    {a d : ℝ} (hd : 0 ≤ d) (hx : ∀ i ∈ S, d < 2*|x i|) :
    (((((Finset.univ : Finset (Finset α)).filter (fun U =>
      signedSubsetSum x U∈Icc a (a+d))).card:ℝ)/(2:ℝ)^(Fintype.card α)))^2 ≤
      1/(((S.card/2:ℕ):ℝ)+1) := by
  let B := (Finset.univ : Finset α).filter (fun i => x i < 0)
  let f (U : Finset α) := U ∆ B
  let c := ∑ i : α, |x i|
  let T := (Finset.univ : Finset (Finset α)).filter (fun U => signedSubsetSum x U∈Icc a (a+d))
  let R := (Finset.univ : Finset (Finset α)).filter (fun U =>
    (∑ i ∈ U,2*|x i|)∈Icc (a+c) (a+c+d))
  have hf : Function.Involutive f := by
    intro U
    unfold f
    rw [symmDiff_assoc,symmDiff_self]
    exact symmDiff_bot _
  have hmem (U : Finset α) : U∈T ↔ f U∈R := by
    simp only [T,R,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [signedSubsetSum_abs_symmDiff,signedSubsetSum_eq_neg_total_add]
    change (-c+(∑ i ∈ f U,2*|x i|))∈Icc a (a+d) ↔ _
    constructor <;> intro h
    · exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hcard : T.card=R.card := Finset.card_bijective f hf.bijective hmem
  change (((T.card:ℝ)/(2:ℝ)^(Fintype.card α)))^2 ≤ _
  rw [hcard]
  exact normalized_card_weighted_subsets_of_large_weights_sq_le (fun i => 2*|x i|) S
    (a:=a+c) hd hx

theorem real_uniform_signedSubsetSum_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Finset α)] [DiscreteMeasurableSpace (Finset α)]
    (x : α → ℝ) (S : Finset α) {a d : ℝ} (hd : 0 ≤ d) (hx : ∀ i ∈ S, d < 2*|x i|) :
    ((PMF.uniformOfFintype (Finset α)).toMeasure.real
      {U | signedSubsetSum x U∈Icc a (a+d)})^2 ≤ 1/(((S.card/2:ℕ):ℝ)+1) := by
  classical
  let A : Set (Finset α) := {U | signedSubsetSum x U∈Icc a (a+d)}
  let T := (Finset.univ : Finset (Finset α)).filter (fun U => signedSubsetSum x U∈Icc a (a+d))
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hcard : Fintype.card A=T.card := Fintype.card_of_subtype T (fun U => by simp [A,T])
  change ((PMF.uniformOfFintype (Finset α)).toMeasure.real A)^2 ≤ _
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply A hA,hcard,Fintype.card_finset,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat]
  exact normalized_card_signedSubsetSum_sq_le x S hd hx

end KacLimitSet2611
