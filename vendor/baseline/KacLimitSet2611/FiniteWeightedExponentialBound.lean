import Mathlib

/-! Any independent weighted sum with a bounded squared weight norm
inherits a uniform absolute exponential moment. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem weightedSum_local_mgf
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ι → Ω → ℝ} (hi : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    {A a L : ℝ} (hA : 0≤A) (hL : 0≤L)
    (hf : ∀ i t, |t|≤a →
      Integrable (fun ω => Real.exp (t*ξ i ω)) μ ∧
      mgf (ξ i) μ t≤Real.exp (A*t^2))
    (S : Finset ι) (w : ι → ℝ) (hw : ∑ i∈S,(w i)^2≤L^2)
    {t : ℝ} (ht : |t| *L≤a) :
    Integrable (fun ω => Real.exp (t*(∑ i∈S,w i*ξ i ω))) μ ∧
    mgf (fun ω => ∑ i∈S,w i*ξ i ω) μ t≤Real.exp (A*t^2*L^2) := by
  let Y (i : ι) (ω : Ω) := w i*ξ i ω
  have hYm (i : ι) : Measurable (Y i) := (hm i).const_mul _
  have hYi : iIndepFun Y μ := hi.comp (fun i x => w i*x)
    (fun i => measurable_id.const_mul _)
  have hwL (i : ι) (hi : i∈S) : |w i|≤L := by
    apply (sq_le_sq₀ (abs_nonneg _) hL).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (fun j (_ : j∈S) => sq_nonneg (w j)) hi).trans hw
  have hBound (i : ι) (hi : i∈S) : |t*w i|≤a := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hwL i hi) (abs_nonneg t)).trans ht
  have hYI (i : ι) (hi : i∈S) : Integrable (fun ω => Real.exp (t*Y i ω)) μ := by
    simpa only [Y,mul_assoc] using (hf i (t*w i) (hBound i hi)).1
  have hYM (i : ι) (hi : i∈S) : mgf (Y i) μ t≤Real.exp ((A*t^2)*(w i)^2) := by
    have hh := (hf i (t*w i) (hBound i hi)).2
    simpa only [mgf,Y,mul_assoc,mul_pow] using hh
  have hsum : (fun ω => ∑ i∈S,w i*ξ i ω)=(∑ i∈S,Y i) := by
    funext ω
    simp only [Finset.sum_apply,Y]
  rw [hsum]
  refine ⟨by simpa only [Finset.sum_apply,Y] using hYi.integrable_exp_mul_sum hYm hYI,?_⟩
  rw [hYi.mgf_sum hYm]
  calc
    _ ≤ ∏ i∈S,Real.exp ((A*t^2)*(w i)^2) :=
      Finset.prod_le_prod (fun i _ => integral_nonneg (fun _ => (Real.exp_pos _).le)) hYM
    _ = Real.exp ((A*t^2)*(∑ i∈S,(w i)^2)) := by rw [←Real.exp_sum,Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (mul_nonneg hA (sq_nonneg t)))

theorem weightedSum_abs_exp_integral_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ι → Ω → ℝ} (hi : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    {A a L t : ℝ} (hA : 0≤A) (hL : 0≤L) (ht : 0≤t)
    (hf : ∀ i t, |t|≤a →
      Integrable (fun ω => Real.exp (t*ξ i ω)) μ ∧
      mgf (ξ i) μ t≤Real.exp (A*t^2))
    (S : Finset ι) (w : ι → ℝ) (hw : ∑ i∈S,(w i)^2≤L^2)
    (hscale : t*L≤a) :
    let X (ω : Ω) := ∑ i∈S,w i*ξ i ω
    Integrable (fun ω => Real.exp (t*|X ω|)) μ ∧
      (∫ ω,Real.exp (t*|X ω|) ∂μ)≤2*Real.exp (A*t^2*L^2) := by
  dsimp only
  let X (ω : Ω) := ∑ i∈S,w i*ξ i ω
  have hXm : Measurable X := Finset.measurable_sum _ (fun i _ => (hm i).const_mul _)
  have hP := weightedSum_local_mgf hi hm hA hL hf S w hw
    (show |t| *L≤a by rwa [abs_of_nonneg ht])
  have hN := weightedSum_local_mgf hi hm hA hL hf S w hw
    (show |-t| *L≤a by rwa [abs_neg,abs_of_nonneg ht])
  have hsum (ω : Ω) : Real.exp (t*|X ω|) ≤ Real.exp (t*X ω)+Real.exp ((-t)*X ω) := by
    rcases le_total 0 (X ω) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h,mul_neg,neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hInt : Integrable (fun ω => Real.exp (t*|X ω|)) μ := by
    apply (hP.1.add hN.1).mono' (hXm.abs.const_mul t).exp.aestronglyMeasurable
    exact ae_of_all _ (fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hsum ω)
  refine ⟨hInt,?_⟩
  calc
    _ ≤ ∫ ω,Real.exp (t*X ω)+Real.exp ((-t)*X ω) ∂μ := integral_mono hInt (hP.1.add hN.1) hsum
    _ = mgf X μ t+mgf X μ (-t) := integral_add hP.1 hN.1
    _ ≤ _ := by
      have hf := add_le_add hP.2 hN.2
      rw [neg_sq,←two_mul] at hf
      exact hf

theorem measureReal_abs_ge_le_exp_of_integral_abs_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {t M D : ℝ} (ht : 0≤t)
    (hI : Integrable (fun ω => Real.exp (t*|X ω|)) μ)
    (hmean : (∫ ω,Real.exp (t*|X ω|) ∂μ)≤D) :
    μ.real {ω | M≤|X ω|} ≤ D*Real.exp (-(t*M)) := by
  have htail := measure_ge_le_exp_mul_mgf (X:=fun ω => |X ω|) M ht hI
  refine htail.trans ?_
  rw [neg_mul,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hmean (Real.exp_pos _).le

end KacLimitSet2611

