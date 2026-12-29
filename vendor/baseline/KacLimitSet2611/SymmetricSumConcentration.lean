import KacLimitSet2611.SymmetricProductSignAverage
import KacLimitSet2611.ProductCoordinateCountTail
import KacLimitSet2611.KacDifferenceSymmetry

/-! Independent symmetric coordinates satisfy a scalar small-ball bound
in terms of a common lower bound for their nontrivial mass. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_symmetric_sum_mem_shortInterval_le {k : ℕ}
    (ν : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (hsym : ∀ i, (ν i).map (fun x : ℝ => -x)=ν i)
    {d p : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hLarge : ∀ i, p≤(ν i).real {x | d < 2*|x|}) (a : ℝ) :
    (Measure.infinitePi ν).real {x | (∑ i : Fin k,x i)∈Icc a (a+d)} ≤
      Real.exp (-((k:ℝ)*p/4))+
        (Real.sqrt (((⌊(k:ℝ)*p/4⌋₊/2:ℕ):ℝ)+1))⁻¹ := by
  classical
  let μ := Measure.infinitePi ν
  let E (_ : Fin k) : Set ℝ := {y | d < 2*|y|}
  have hE (i : Fin k) : MeasurableSet (E i) :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id.abs)
  let q := (k:ℝ)*p/4
  let m := ⌊q⌋₊
  let C := (Real.sqrt (((m/2:ℕ):ℝ)+1))⁻¹
  let N := productCoordinateHitCount E
  let B : Set (Fin k → ℝ) := {x | N x < m}
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hB : MeasurableSet B :=
    measurableSet_lt (measurable_productCoordinateHitCount E hE) measurable_const
  have hb : μ.real B≤Real.exp (-q) := by
    have hq : 0 ≤ q := by unfold q; positivity
    have hl : (m:ℝ)≤q := Nat.floor_le hq
    exact (measureReal_mono (fun x hx =>
      (Nat.cast_lt.mpr (show N x < m from hx)).trans_le hl)).trans
      (measureReal_productCoordinateHitCount_lt_le ν E hE hp hLarge)
  let T (x : Fin k → ℝ) := (Finset.univ : Finset (Finset (Fin k))).filter
    (fun U => signedSubsetSum x U∈Icc a (a+d))
  let f (x : Fin k → ℝ) := (T x).card/(2:ℝ)^(Fintype.card (Fin k))
  have h0 (x : Fin k → ℝ) : 0 ≤ f x := by unfold f; positivity
  have h1 (x : Fin k → ℝ) : f x≤1 := by
    have hh : (T x).card ≤ 2^(Fintype.card (Fin k)) :=
      (Finset.card_le_univ _).trans_eq Fintype.card_finset
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hh)
  have hF : Measurable f := by
    have hS : Measurable (fun x : Fin k → ℝ => ∑ i : Fin k,x i) :=
      Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
    let A (U : Finset (Fin k)) : Set (Fin k → ℝ) := {x | signedSubsetSum x U∈Icc a (a+d)}
    have hA (U : Finset (Fin k)) : MeasurableSet (A U) :=
      measurableSet_Icc.preimage (hS.comp (measurePreserving_finset_sign_change ν hsym U).measurable)
    have hcount : (fun x : Fin k → ℝ => ((T x).card:ℝ)) =
        fun x => ∑ U : Finset (Fin k), (A U).indicator (fun _ => (1:ℝ)) x := by
      funext x
      simp only [T,A,Set.indicator_apply,Set.mem_setOf_eq,Finset.card_eq_sum_ones,
        Nat.cast_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro U _
      split_ifs <;> norm_num
    have hm : Measurable (fun x : Fin k → ℝ => ((T x).card:ℝ)) := by
      rw [hcount]
      exact Finset.measurable_sum _ (fun U _ => measurable_const.indicator (hA U))
    exact hm.div_const _
  have hInt : Integrable f μ := (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 x)]; exact h1 x))
  have hC₀ (x : Fin k → ℝ) (hx : x∉B) : f x≤C := by
    let S := (Finset.univ : Finset (Fin k)).filter (fun i => d<2*|x i|)
    have hSm : m≤S.card := by
      change ¬N x < m at hx
      exact le_of_not_gt hx
    have hSm' : ((m/2:ℕ):ℝ)+1 ≤ ((S.card/2:ℕ):ℝ)+1 :=
      add_le_add_left (Nat.cast_le.mpr (Nat.div_le_div_right hSm)) 1
    have hden : (0:ℝ)<((m/2:ℕ):ℝ)+1 := by positivity
    have hsq : (f x)^2 ≤ 1/(((S.card/2:ℕ):ℝ)+1) :=
      normalized_card_signedSubsetSum_sq_le x S hd (fun i hi => (Finset.mem_filter.mp hi).2)
    have he : C^2=1/(((m/2:ℕ):ℝ)+1) := by
      unfold C
      rw [inv_pow,Real.sq_sqrt hden.le,one_div]
    apply (sq_le_sq₀ (h0 x) hC).mp
    exact hsq.trans ((one_div_le_one_div_of_le hden hSm').trans_eq he.symm)
  have hIntB : Integrable (B.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hB
  have hdom (x : Fin k → ℝ) : f x ≤ B.indicator (fun _ => (1:ℝ)) x+C := by
    by_cases hx : x∈B
    · rw [Set.indicator_of_mem hx]
      exact (h1 x).trans (le_add_of_nonneg_right hC)
    · rw [Set.indicator_of_notMem hx,zero_add]
      exact hC₀ x hx
  have ha := integral_mono hInt (hIntB.add (integrable_const C)) hdom
  change _ ≤ ∫ x, B.indicator (fun _ => (1:ℝ)) x+C ∂μ at ha
  rw [integral_add hIntB (integrable_const C),integral_indicator hB,integral_const,integral_const] at ha
  have hbe : (μ.restrict B).real univ=μ.real B := by simp [measureReal_def]
  simp only [smul_eq_mul,mul_one,hbe,probReal_univ (μ:=μ),one_mul] at ha
  change μ.real {x | (∑ i : Fin k,x i)∈Icc a (a+d)} ≤ Real.exp (-q)+C
  rw [measureReal_symmetric_sum_eq_integral_signed_fraction ν hsym a (a+d)]
  exact ha.trans (add_le_add_left hb C)

theorem measureReal_replicated_coefficient_differences_mem_shortInterval_le {k : ℕ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {r p : ℝ} (hr : 0 ≤ r) (hp₀ : 0 ≤ p) (hp₁ : p≤1)
    (h : ∀ a : ℝ, ν.real (Icc (a-r) (a+r))≤1-p) (a : ℝ) :
    (Measure.infinitePi (fun _ : Fin k => coefficientDifferenceMeasure ν)).real
        {x | (∑ i : Fin k,x i)∈Icc a (a+2*r)} ≤
      Real.exp (-((k:ℝ)*p/4))+
        (Real.sqrt (((⌊(k:ℝ)*p/4⌋₊/2:ℕ):ℝ)+1))⁻¹ := by
  letI : IsProbabilityMeasure (coefficientDifferenceMeasure ν) := coefficientDifferenceMeasure_probability ν
  apply measureReal_symmetric_sum_mem_shortInterval_le _ (fun _ => coefficientDifferenceMeasure_map_neg ν)
    (mul_nonneg (by norm_num) hr) hp₀ _ a
  intro _
  have he : {x : ℝ | 2*r < 2*|x|}={x : ℝ | r < |x|} := by
    ext x
    change 2*r < 2*|x| ↔ r < |x|
    constructor <;> intro hh <;> linarith only [hh]
  rw [he]
  exact coefficientDifferenceMeasure_abs_gt_of_interval_bound hp₁ h

end KacLimitSet2611
