import KacChapterSeven.LaplaceCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def FragmentBound (d n : ℕ) (x : Path) :=
  ∀ j ≤ n, |∑ i ∈ Finset.Ico (j/d*d) j, x i| ≤ 32*logHorizon n*√d

theorem fragment_constant {d n j : ℕ} (hd : 0 < d) (hn : 1 ≤ logHorizon n) :
    growingBlockDeviation (fun _ => d) 3 1 0 n (j/d*d) j ≤ 32*logHorizon n*√d := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hj : (↑(j-j/d*d:ℕ):ℝ) ≤ d := by
    exact_mod_cast (show j-j/d*d ≤ d by have := Nat.lt_div_mul_add (a:=j) hd; omega)
  unfold growingBlockDeviation
  simp only [Real.rpow_zero,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,one_div,div_inv_eq_mul]
  have hb : √(3*↑(j-j/d*d:ℕ)*(8*logHorizon n)) ≤ 8*logHorizon n*√d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hd'.le]
    linarith only [mul_le_mul_of_nonneg_right hj (zero_le_one.trans hn),
      mul_le_mul_of_nonneg_right (show logHorizon n ≤ (logHorizon n)^2 by nlinarith only [hn]) hd'.le,
      mul_nonneg (zero_le_one.trans hn) hd'.le]
  unfold logHorizon at *
  linarith only [hb]

theorem fragment_event {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ} {d n : ℕ}
    (hd : 0 < d) (hn : 1 ≤ logHorizon n) (hb : B ≤ √d) (hl : LocalLaplace ν B) :
    ∃ E : Set Path, MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤
      2*((n:ℝ)+2)^(-6:ℝ) ∧ ∀ x ∉ E, FragmentBound d n x := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hm (i : ℕ) := (show Measurable (fun x : Path => x i) from measurable_pi_apply i)
  have hv (i : ℕ) (t : ℝ) (ht : |t| ≤ 1/√d) :
      Integrable (fun x : Path => Real.exp (t*x i)) (iidCoefficientMeasure ν) ∧
      mgf (fun x : Path => x i) (iidCoefficientMeasure ν) t ≤ Real.exp (t^2*(3*(d:ℝ)^(0:ℝ))) := by
    have hr := hl t ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
      ((le_div_iff₀ (by positivity)).mp ht))
    have he : MeasurePreserving (fun x : Path => x i) (iidCoefficientMeasure ν) ν :=
      measurePreserving_eval_infinitePi _ i
    refine ⟨he.integrable_comp_of_integrable hr.1,?_⟩
    have ho := he.hasLaw.integral_comp (f:=fun x => Real.exp (t*x)) (by fun_prop)
    rw [Real.rpow_zero,mul_one,mul_comm (t^2)]
    exact ho.trans_le hr.2
  obtain ⟨E,hE,hb',hw⟩ := interval_deviation hm (iidCoefficient_independent ν)
    (d:=fun _ => d) (fun _ => hd) monotone_const (by norm_num : (0:ℝ) ≤ 3)
    zero_lt_one (r:=0) hv n
  refine ⟨E,hE,hb',?_⟩
  intro x hx j hj
  exact (hw _ hx _ ((Nat.div_mul_le_self j d).trans hj) _ hj).trans (fragment_constant hd hn)

end KacChapterSeven
