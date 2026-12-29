import KacLimitSet2611.KacPairedLindleyRecurrence
import KacLimitSet2611.StandardizedConvolutionCDFRate

/-! A finite \(p\)-th moment gives an eventual coefficient envelope of
any polynomial order \(\tau\) with \(p\tau>1\). -/
open MeasureTheory Filter Set Finset
open scoped Topology

namespace KacLimitSet2611

theorem integrable_abs_rpow_standardGaussian_of_le_three {p : ℝ}
    (hp : 0 < p) (h₃ : p ≤ 3) :
    Integrable (fun x : ℝ => |x|^p) (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨a,ha,hG⟩ := hasAbsoluteExponentialMoment_standardGaussian
  apply integrable_abs_rpow_of_le measurable_id hp h₃
  simpa only [← Real.rpow_natCast] using integrable_abs_pow_of_abs_exp ha hG 3

theorem ae_iidCoefficient_rpow_envelope
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p τ : ℝ}
    (hp : 0<p) (hτ : 0≤τ) (hτp : 1<τ*p)
    (hP : Integrable (fun x : ℝ => |x|^p) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ A ≥ (0:ℝ), ∀ n : ℕ, |ξ n| ≤ A*((n:ℝ)+1)^τ := by
  let μ := iidCoefficientMeasure ν
  let M := ∫ x : ℝ, |x|^p ∂ν
  let w (n : ℕ) := ((n:ℝ)+1)^τ
  let E (n : ℕ) := {ξ : ℕ → ℝ | w n < |ξ n|}
  have hM : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  have hw (n : ℕ) : 1 ≤ w n := by
    have hb : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hb hτ
  have hf : Measurable (fun x : ℝ => |x|^p) :=
    (Real.continuous_rpow_const hp.le).measurable.comp measurable_id.abs
  have hE (n : ℕ) : μ.real (E n) ≤ M*((n:ℝ)+1)^(-(τ*p)) := by
    let F (ξ : ℕ → ℝ) := |ξ n|^p
    have hZ := iidCoefficient_hasLaw ν n
    have hInt : Integrable F μ := by
      rw [← hZ.map_eq] at hP
      exact hP.comp_measurable (measurable_pi_apply _)
    have hEq : (∫ ξ,F ξ ∂μ)=M := hZ.integral_comp hf.aestronglyMeasurable
    have hN : 0 < (n:ℝ)+1 := by positivity
    let T := ((n:ℝ)+1)^(τ*p)
    have hT : 0<T := Real.rpow_pos_of_pos hN _
    have hT' : T=(w n)^p := Real.rpow_mul hN.le _ _
    have hsub : E n ⊆ {ξ | T ≤ F ξ} := by
      intro ξ hξ
      rw [hT']
      exact Real.rpow_le_rpow (zero_le_one.trans (hw n)) (le_of_lt hξ) hp.le
    have hBound := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ξ : ℕ → ℝ => Real.rpow_nonneg (abs_nonneg (ξ n)) p) hInt T
    rw [hEq] at hBound
    apply (measureReal_mono hsub).trans
    rw [Real.rpow_neg hN.le,←div_eq_mul_inv]
    apply (le_div_iff₀ hT).2
    simpa only [mul_comm T] using hBound
  have hSum : Summable (fun n => μ.real (E n)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show -(τ*p) < -1 by linarith))
    simp only [Nat.cast_add,Nat.cast_one] at h
    exact (h.mul_left M).of_nonneg_of_le (fun _ => measureReal_nonneg) hE
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hSum] with ξ hξ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hξ
  let A := 1+∑ j∈range N, |ξ j|
  have hS : 0 ≤ ∑ j∈range N, |ξ j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : 1≤A := le_add_of_nonneg_right hS
  refine ⟨A,zero_le_one.trans hA,?_⟩
  intro n
  by_cases hn : n < N
  · have hsum := Finset.single_le_sum (f:=fun j => |ξ j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
    have h := hsum.trans (le_add_of_nonneg_left (show (0:ℝ)≤1 by norm_num))
    exact h.trans (le_mul_of_one_le_right (zero_le_one.trans hA) (hw n))
  · exact (le_of_not_gt (hN n (le_of_not_gt hn))).trans
      (le_mul_of_one_le_left (zero_le_one.trans (hw n)) hA)

end KacLimitSet2611

