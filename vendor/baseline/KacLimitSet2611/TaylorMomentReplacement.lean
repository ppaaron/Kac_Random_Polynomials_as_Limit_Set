import Mathlib

/-! One smooth Lindeberg replacement, with exact cancellation of the two
matching moments and an explicit third-absolute-moment error. -/
open MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def momentTaylorTwo (f : ℝ → ℝ) (z x : ℝ) : ℝ :=
  f z+(iteratedDeriv 1 f z)*x+(iteratedDeriv 2 f z)*x^2/2

theorem abs_sub_momentTaylorTwo_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : ∀ z, |iteratedDeriv 3 f z|≤M) (z x : ℝ) :
    |f (z+x)-momentTaylorTwo f z x|≤M*|x|^3/6 := by
  by_cases h : x=0
  · simp [h,momentTaylorTwo]
  let S := uIcc z (z+x)
  have hz : z≠z+x := by intro he; apply h; linarith
  have hS : UniqueDiffOn ℝ S := by
    change UniqueDiffOn ℝ (Icc (min z (z+x)) (max z (z+x)))
    apply uniqueDiffOn_Icc
    by_cases hle : z≤z+x
    · rw [min_eq_left hle,max_eq_right hle]
      exact lt_of_le_of_ne hle hz
    · have hh := lt_of_not_ge hle
      rw [min_eq_right hh.le,max_eq_left hh.le]
      exact hh
  have hzS : z∈S := left_mem_uIcc
  have hI1 : iteratedDerivWithin 1 f S z=iteratedDeriv 1 f z :=
    iteratedDerivWithin_eq_iteratedDeriv hS (hf.contDiffAt.of_le (by norm_num)) hzS
  have hI2 : iteratedDerivWithin 2 f S z=iteratedDeriv 2 f z :=
    iteratedDerivWithin_eq_iteratedDeriv hS (hf.contDiffAt.of_le (by norm_num)) hzS
  obtain ⟨u,_,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hz hf.contDiffOn
  have hTaylor : taylorWithinEval f 2 S z (z+x)=momentTaylorTwo f z x := by
    rw [show (2:ℕ)=1+1 by decide,taylorWithinEval_succ,
      show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval]
    rw [show z+x-z=x by ring]
    norm_num [hI1,hI2,momentTaylorTwo,smul_eq_mul]
    ring
  change f (z+x)-taylorWithinEval f 2 S z (z+x) = _ at hu
  rw [hTaylor,show z+x-z=x by ring] at hu
  rw [hu]
  norm_num [abs_mul,abs_div,abs_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM u)
    (pow_nonneg (abs_nonneg _) _)) (by norm_num)

theorem abs_integral_sub_momentTaylorTwo_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) {M : ℝ} (hM : ∀ z, |iteratedDeriv 3 f z|≤M)
    (z : ℝ) (hu : Integrable (fun x => f (z+x)) μ)
    (h₁ : Integrable (fun x : ℝ => x) μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (h₃ : Integrable (fun x : ℝ => |x|^3) μ) :
    |(∫ x,f (z+x) ∂μ)-(∫ x,momentTaylorTwo f z x ∂μ)|≤
      (M/6)*(∫ x : ℝ, |x|^3 ∂μ) := by
  have hT : Integrable (momentTaylorTwo f z) μ := by
    simpa only [momentTaylorTwo] using
      ((integrable_const (f z)).add (h₁.const_mul (iteratedDeriv 1 f z))).add
        ((h₂.const_mul (iteratedDeriv 2 f z)).div_const 2)
  rw [←integral_sub hu hT]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono (hu.sub hT).abs (h₃.const_mul _)
  intro x
  exact (abs_sub_momentTaylorTwo_le hf hM z x).trans_eq (by ring)

theorem integral_momentTaylorTwo_eq_of_two_moments
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (z : ℝ)
    (hm₁ : Integrable (fun x : ℝ => x) μ) (hn₁ : Integrable (fun x : ℝ => x) ν)
    (hm₂ : Integrable (fun x : ℝ => x^2) μ) (hn₂ : Integrable (fun x : ℝ => x^2) ν)
    (h₁ : (∫ x : ℝ,x ∂μ)=(∫ x : ℝ,x ∂ν))
    (h₂ : (∫ x : ℝ,x^2 ∂μ)=(∫ x : ℝ,x^2 ∂ν)) :
    (∫ x,momentTaylorTwo f z x ∂μ)=(∫ x,momentTaylorTwo f z x ∂ν) := by
  have he (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hI : Integrable (fun x : ℝ => x) ρ) (hJ : Integrable (fun x : ℝ => x^2) ρ) :
      (∫ x,momentTaylorTwo f z x ∂ρ) =
      f z+(iteratedDeriv 1 f z)*(∫ x : ℝ,x ∂ρ)+
        (iteratedDeriv 2 f z)*(∫ x : ℝ,x^2 ∂ρ)/2 := by
    unfold momentTaylorTwo
    have hA : Integrable (fun x : ℝ => f z+(iteratedDeriv 1 f z)*x) ρ :=
      (integrable_const _).add (hI.const_mul _)
    have hB : Integrable (fun x : ℝ => (iteratedDeriv 2 f z)*x^2/2) ρ :=
      (hJ.const_mul _).div_const _
    have hC : Integrable (fun x : ℝ => (iteratedDeriv 1 f z)*x) ρ := hI.const_mul _
    rw [integral_add hA hB,integral_add (integrable_const _) hC,integral_const,
      integral_const_mul,integral_div,integral_const_mul]
    simp
  rw [he μ hm₁ hm₂,he ν hn₁ hn₂,h₁,h₂]

theorem abs_integral_difference_le_of_two_moments
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ} (hM : ∀ z, |iteratedDeriv 3 f z|≤M)
    (z : ℝ) (hFm : Integrable (fun x => f (z+x)) μ) (hFn : Integrable (fun x => f (z+x)) ν)
    (hm₁ : Integrable (fun x : ℝ => x) μ) (hn₁ : Integrable (fun x : ℝ => x) ν)
    (hm₂ : Integrable (fun x : ℝ => x^2) μ) (hn₂ : Integrable (fun x : ℝ => x^2) ν)
    (hm₃ : Integrable (fun x : ℝ => |x|^3) μ) (hn₃ : Integrable (fun x : ℝ => |x|^3) ν)
    (h₁ : (∫ x : ℝ,x ∂μ)=(∫ x : ℝ,x ∂ν)) (h₂ : (∫ x : ℝ,x^2 ∂μ)=(∫ x : ℝ,x^2 ∂ν)) :
    |(∫ x,f (z+x) ∂μ)-(∫ x,f (z+x) ∂ν)|≤
      (M/6)*((∫ x : ℝ,|x|^3 ∂μ)+(∫ x : ℝ,|x|^3 ∂ν)) := by
  let F := ∫ x,f (z+x) ∂μ
  let G := ∫ x,f (z+x) ∂ν
  let T := ∫ x,momentTaylorTwo f z x ∂ν
  have hT := integral_momentTaylorTwo_eq_of_two_moments μ ν f z hm₁ hn₁ hm₂ hn₂ h₁ h₂
  have hA := abs_integral_sub_momentTaylorTwo_le μ hf hM z hFm hm₁ hm₂ hm₃
  have hB := abs_integral_sub_momentTaylorTwo_le ν hf hM z hFn hn₁ hn₂ hn₃
  rw [hT] at hA
  change |F-G|≤_
  calc
    _ = |(F-T)+(T-G)| := by congr 1; ring
    _ ≤ |F-T|+|T-G| := abs_add_le _ _
    _ = |F-T|+|G-T| := by rw [abs_sub_comm T G]
    _ ≤ _ := (add_le_add hA hB).trans_eq (by ring)

end KacLimitSet2611

