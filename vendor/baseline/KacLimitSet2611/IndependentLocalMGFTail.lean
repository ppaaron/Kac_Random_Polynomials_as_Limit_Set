import Mathlib

/-! Chernoff's inequality for finite independent sums with a local
quadratic moment generating function bound. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem local_mgf_sum_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hm : ∀ i,Measurable (X i)) (hi : iIndepFun X μ)
    (S : Finset ι) (V : ι → ℝ) (t : ℝ)
    (h : ∀ i∈S, Integrable (fun ω => Real.exp (t*X i ω)) μ ∧
      mgf (X i) μ t ≤ Real.exp (t^2*V i)) :
    Integrable (fun ω => Real.exp (t*(∑ i∈S,X i ω))) μ ∧
      mgf (fun ω => ∑ i∈S,X i ω) μ t ≤ Real.exp (t^2*(∑ i∈S,V i)) := by
  have he : (fun ω => ∑ i∈S,X i ω)=(∑ i∈S,X i) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [he]
  refine ⟨by simpa only [Finset.sum_apply] using
    hi.integrable_exp_mul_sum hm (fun i hi => (h i hi).1),?_⟩
  rw [hi.mgf_sum hm,Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => integral_nonneg (fun _ => (Real.exp_pos _).le))
    (fun i hi => (h i hi).2)

theorem measureReal_abs_independent_sum_gt_le_of_local_mgf
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hm : ∀ i,Measurable (X i)) (hi : iIndepFun X μ)
    (S : Finset ι) (V : ι → ℝ) {R u v : ℝ}
    (hR : 0 < R) (hu : 0 < u) (hv : 0 ≤ v) (hV : ∑ i∈S,V i ≤ v)
    (h : ∀ t, |t|≤R → ∀ i∈S, Integrable (fun ω => Real.exp (t*X i ω)) μ ∧
      mgf (X i) μ t ≤ Real.exp (t^2*V i)) :
    μ.real {ω | 2*(Real.sqrt (v*u)+u/R) < |∑ i∈S,X i ω|} ≤ 2*Real.exp (-u) := by
  let B := Real.sqrt (v*u)+u/R
  let t := u/B
  let Y (ω : Ω) := ∑ i∈S,X i ω
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos hu hR)
  have ht : 0 < t := div_pos hu hB
  have htR : t ≤ R := by
    apply (div_le_iff₀ hB).mpr
    unfold B
    have hh : R*(u/R)=u := by field_simp [hR.ne']
    rw [mul_add,hh]
    exact le_add_of_nonneg_left (by positivity)
  have htB : t*B=u := div_mul_cancel₀ u hB.ne'
  have htV : t^2*v ≤ u := by
    have hk : t*Real.sqrt (v*u) ≤ u := calc
      _ ≤ t*B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hu.le hR.le)) ht.le
      _ = u := htB
    have hs := pow_le_pow_left₀ (by positivity) hk 2
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hv hu.le),←mul_assoc,sq u] at hs
    exact le_of_mul_le_mul_right hs hu
  have hMGF (s : ℝ) (hs : |s|≤R) :
      Integrable (fun ω => Real.exp (s*Y ω)) μ ∧ mgf Y μ s ≤ Real.exp (s^2*v) := by
    obtain ⟨hI,hE⟩ := local_mgf_sum_of_iIndepFun hm hi S V s (h s hs)
    exact ⟨hI,hE.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hV (sq_nonneg _)))⟩
  obtain ⟨hI₁,hP₁⟩ := hMGF t (by rwa [abs_of_pos ht])
  obtain ⟨hI₂,hP₂⟩ := hMGF (-t) (by rwa [abs_neg,abs_of_pos ht])
  have hE : Real.exp (-t*(2*B))*Real.exp (t^2*v) ≤ Real.exp (-u) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [htB,htV,show -t*(2*B) = -2*(t*B) by ring]
  have hp : μ.real {ω | 2*B ≤ Y ω} ≤ Real.exp (-u) :=
    (measure_ge_le_exp_mul_mgf _ ht.le hI₁).trans
      ((mul_le_mul_of_nonneg_left hP₁ (Real.exp_pos _).le).trans hE)
  have hn : μ.real {ω | Y ω ≤ -(2*B)} ≤ Real.exp (-u) := by
    have h := (measure_le_le_exp_mul_mgf (-(2*B)) (neg_nonpos.mpr ht.le) hI₂).trans
      (mul_le_mul_of_nonneg_left hP₂ (Real.exp_pos _).le)
    exact h.trans (by simpa only [neg_neg, mul_neg, neg_mul, neg_sq] using hE)
  have hset : {ω | 2*B < |Y ω|} ⊆ {ω | 2*B ≤ Y ω} ∪ {ω | Y ω ≤ -(2*B)} := by
    intro ω hw
    change 2*B < |Y ω| at hw
    rcases lt_abs.mp hw with hp | hn
    · exact Or.inl hp.le
    · exact Or.inr (show Y ω ≤ -(2*B) by linarith only [hn])
  exact (measureReal_mono hset).trans ((measureReal_union_le _ _).trans
    ((add_le_add hp hn).trans_eq (by ring)))

end KacLimitSet2611

