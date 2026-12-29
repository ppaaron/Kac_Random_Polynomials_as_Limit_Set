import KacLimitSet2611.PartitionCandidateCells
import KacLimitSet2611.ChernoffUpper
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi

/-! A simple exponential moment gives a lower-tail bound for the number
of large coordinates in a finite product. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def productCoordinateHitCount {k : ℕ} (E : Fin k → Set ℝ)
    (x : Fin k → ℝ) : ℕ :=
  finiteCandidateCellCount (fun i => (fun y : Fin k → ℝ => y i) ⁻¹' E i) x

theorem measurable_productCoordinateHitCount {k : ℕ} (E : Fin k → Set ℝ)
    (hE : ∀ i,MeasurableSet (E i)) : Measurable (productCoordinateHitCount E) :=
  measurable_finiteCandidateCellCount _ (fun i => (hE i).preimage (measurable_pi_apply i))

theorem measureReal_productCoordinateHitCount_lt_le {k : ℕ}
    (ν : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (E : Fin k → Set ℝ) (hE : ∀ i,MeasurableSet (E i))
    {p : ℝ} (hp : 0 ≤ p) (hprob : ∀ i, p≤(ν i).real (E i)) :
    (Measure.infinitePi ν).real {x | (productCoordinateHitCount E x:ℝ) < (k:ℝ)*p/4} ≤
      Real.exp (-((k:ℝ)*p/4)) := by
  classical
  let μ := Measure.infinitePi ν
  let f (i : Fin k) (y : ℝ) := 1-(E i).indicator (fun _ => (1/2:ℝ)) y
  let F (x : Fin k → ℝ) := ∏ i : Fin k,f i (x i)
  let N (x : Fin k → ℝ) := productCoordinateHitCount E x
  let q := (k:ℝ)*p/4
  let u := Real.exp (-(Real.log 2)*q)
  have hf (i : Fin k) : Measurable (f i) :=
    measurable_const.sub (measurable_const.indicator (hE i))
  have hfval (i : Fin k) (y : ℝ) : f i y=(if y∈E i then (1/2:ℝ) else 1) := by
    by_cases h : y∈E i <;> norm_num [f,Set.indicator_apply,h]
  have hf₀ (i : Fin k) (y : ℝ) : 0 ≤ f i y := by rw [hfval]; split_ifs <;> norm_num
  have hf₁ (i : Fin k) (y : ℝ) : f i y ≤ 1 := by rw [hfval]; split_ifs <;> norm_num
  have hF₀ (x : Fin k → ℝ) : 0 ≤ F x := Finset.prod_nonneg (fun i _ => hf₀ i (x i))
  have hF₁ (x : Fin k → ℝ) : F x ≤ 1 :=
    Finset.prod_le_one (fun i _ => hf₀ i (x i)) (fun i _ => hf₁ i (x i))
  have hm : Measurable F := Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
  have hi : Integrable F μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hF₀ x)]; exact hF₁ x))
  have he (x : Fin k → ℝ) : F x=Real.exp (-(Real.log 2)*(N x:ℝ)) := by
    have h : F x=(1/2:ℝ)^(N x) := by
      simp only [F,hfval,Finset.prod_ite,Finset.prod_const,one_pow,mul_one]
      rfl
    rw [h,show (1/2:ℝ)=Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,
      ←Real.exp_nat_mul]
    congr 1
    ring
  have hmean (i : Fin k) : (∫ x : Fin k → ℝ, f i (x i) ∂μ) ≤ Real.exp (-p/2) := by
    have hl : HasLaw (fun x : Fin k → ℝ => x i) (ν i) μ :=
      ⟨(measurable_pi_apply i).aemeasurable,Measure.infinitePi_map_eval ν i⟩
    have he := hl.integral_comp (hf i).aestronglyMeasurable
    change (∫ x : Fin k → ℝ, f i (x i) ∂μ)=(∫ x, f i x ∂ν i) at he
    rw [he]
    unfold f
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator (hE i)),
      integral_const,integral_indicator (hE i),integral_const]
    simp only [measureReal_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul]
    change 1-(ν i).real (E i)*(1/2)≤_
    exact (by linarith only [hprob i] : 1-(ν i).real (E i)*(1/2)≤1-p/2).trans
      (by linarith only [Real.add_one_le_exp (-p/2)])
  have hmgf : (∫ x, F x ∂μ) ≤ Real.exp (-((k:ℝ)*p/2)) := by
    have hIndependent : iIndepFun (fun i (x : Fin k → ℝ) => f i (x i)) μ :=
      iIndepFun_infinitePi (P:=ν) (X:=f) hf
    unfold F
    rw [hIndependent.integral_fun_prod_eq_prod_integral
      (fun i => ((hf i).comp (measurable_pi_apply i)).aestronglyMeasurable)]
    calc
      _ ≤ ∏ _ : Fin k,Real.exp (-p/2) :=
        Finset.prod_le_prod (fun i _ => integral_nonneg (fun y => hf₀ i (y i))) (fun i _ => hmean i)
      _ = _ := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_nat_mul]
        congr 1
        ring
  let B : Set (Fin k → ℝ) := {x | (N x:ℝ)<q}
  have hsub : B ⊆ {x | u≤F x} := by
    intro x hx
    rw [mem_setOf_eq,he]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hx.le (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF₀) hi u
  have hu : 0 < u := Real.exp_pos _
  have hb : μ.real B ≤ Real.exp (-((k:ℝ)*p/2))/u := by
    apply (le_div_iff₀' hu).mpr
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hu.le).trans (h.trans hmgf)
  refine hb.trans ?_
  unfold u
  rw [←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hq : 0 ≤ q := by unfold q; positivity
  have hlog : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h' := mul_le_mul_of_nonneg_right hlog hq
  unfold q at *
  linarith only [h']

end KacLimitSet2611
