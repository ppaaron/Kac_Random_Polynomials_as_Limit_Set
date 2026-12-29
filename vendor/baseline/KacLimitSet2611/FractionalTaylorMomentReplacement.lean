import KacLimitSet2611.TaylorMomentReplacement

/-! A smooth test has a Taylor remainder of order \(2+\gamma\) under
bounded second and third derivatives, for \(0<\gamma\le 1\). -/
open MeasureTheory Set

namespace KacLimitSet2611

private theorem abs_first_order_taylor_remainder_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (hM : ∀ z, |iteratedDeriv 2 f z| ≤ M) (z x : ℝ) :
    |f (z+x) - (f z+iteratedDeriv 1 f z*x)| ≤ M*|x|^2/2 := by
  by_cases hx : x=0
  · simp [hx]
  let S := uIcc z (z+x)
  have hz : z ≠ z+x := by intro h; apply hx; linarith
  have hS : UniqueDiffOn ℝ S := by
    change UniqueDiffOn ℝ (Icc (min z (z+x)) (max z (z+x)))
    apply uniqueDiffOn_Icc
    rcases lt_or_gt_of_ne hz with h | h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le,max_eq_left h.le]
      exact h
  have hOne : iteratedDerivWithin 1 f S z=iteratedDeriv 1 f z :=
    iteratedDerivWithin_eq_iteratedDeriv hS (hf.contDiffAt.of_le (by norm_num)) left_mem_uIcc
  obtain ⟨u,_,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) hz hf.contDiffOn
  have hTaylor : taylorWithinEval f 1 S z (z+x)=f z+iteratedDeriv 1 f z*x := by
    rw [show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval,
      show z+x-z=x by ring]
    norm_num [hOne,smul_eq_mul]
    ring
  change f (z+x)-taylorWithinEval f 1 S z (z+x) = _ at hu
  rw [hTaylor,show z+x-z=x by ring] at hu
  rw [hu]
  norm_num [abs_mul,abs_div,abs_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM u) (sq_nonneg _)) (by norm_num)

theorem abs_sub_momentTaylorTwo_le_fractional {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) {M γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hM₂ : ∀ z, |iteratedDeriv 2 f z| ≤ M) (hM₃ : ∀ z, |iteratedDeriv 3 f z| ≤ M)
    (z x : ℝ) :
    |f (z+x)-momentTaylorTwo f z x| ≤ M*|x|^(2+γ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hM₂ z)
  by_cases hx : |x| ≤ 1
  · have hcast : |x|^3 = |x|^(3:ℝ) := (Real.rpow_natCast _ 3).symm
    have hPow : |x|^3 ≤ |x|^(2+γ) := by
      rw [hcast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx (by positivity) (by linarith)
    exact (abs_sub_momentTaylorTwo_le hf hM₃ z x).trans
      ((div_le_self (mul_nonneg hM (pow_nonneg (abs_nonneg _) _)) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hPow hM))
  · have hcast : |x|^2 = |x|^(2:ℝ) := (Real.rpow_two _).symm
    have hPow : |x|^2 ≤ |x|^(2+γ) := by
      rw [hcast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) (by linarith)
    have ht := abs_first_order_taylor_remainder_le (hf.of_le (by norm_num)) hM₂ z x
    have hquad : |iteratedDeriv 2 f z*x^2/2| ≤ M*|x|^2/2 := by
      rw [abs_div,abs_mul,abs_pow,show |(2:ℝ)|=2 by norm_num]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₂ z) (sq_nonneg |x|))
        (by norm_num : 0 ≤ (2:ℝ))
    unfold momentTaylorTwo
    rw [← sub_sub]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ M*|x|^2/2 + M*|x|^2/2 := add_le_add ht hquad
      _ = M*|x|^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow hM

private theorem abs_integral_sub_taylor_le_of_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ} {z M p : ℝ}
    (hRm : ∀ x, |f (z+x)-momentTaylorTwo f z x| ≤ M*|x|^p)
    (hF : Integrable (fun x => f (z+x)) μ)
    (h₁ : Integrable (fun x : ℝ => x) μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hp : Integrable (fun x : ℝ => |x|^p) μ) :
    |(∫ x,f (z+x) ∂μ)-(∫ x,momentTaylorTwo f z x ∂μ)| ≤
      M*(∫ x : ℝ,|x|^p ∂μ) := by
  have hT : Integrable (momentTaylorTwo f z) μ :=
    ((integrable_const (f z)).add (h₁.const_mul (iteratedDeriv 1 f z))).add
      ((h₂.const_mul (iteratedDeriv 2 f z)).div_const 2)
  rw [← integral_sub hF hT,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hF.sub hT).abs (hp.const_mul _) hRm)

/-- Matching moments cancel the quadratic polynomial for any pointwise Taylor bound. -/
theorem abs_integral_difference_le_of_fractional_remainder
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {z M p : ℝ}
    (hRm : ∀ x, |f (z+x)-momentTaylorTwo f z x| ≤ M*|x|^p)
    (hFm : Integrable (fun x => f (z+x)) μ) (hFn : Integrable (fun x => f (z+x)) ν)
    (hm₁ : Integrable (fun x : ℝ => x) μ) (hn₁ : Integrable (fun x : ℝ => x) ν)
    (hm₂ : Integrable (fun x : ℝ => x^2) μ) (hn₂ : Integrable (fun x : ℝ => x^2) ν)
    (hmp : Integrable (fun x : ℝ => |x|^p) μ) (hnp : Integrable (fun x : ℝ => |x|^p) ν)
    (h₁ : (∫ x : ℝ,x ∂μ)=(∫ x : ℝ,x ∂ν)) (h₂ : (∫ x : ℝ,x^2 ∂μ)=(∫ x : ℝ,x^2 ∂ν)) :
    |(∫ x,f (z+x) ∂μ)-(∫ x,f (z+x) ∂ν)| ≤
      M*((∫ x : ℝ,|x|^p ∂μ)+(∫ x : ℝ,|x|^p ∂ν)) := by
  let F := ∫ x,f (z+x) ∂μ
  let G := ∫ x,f (z+x) ∂ν
  let T := ∫ x,momentTaylorTwo f z x ∂ν
  have hT := integral_momentTaylorTwo_eq_of_two_moments μ ν f z hm₁ hn₁ hm₂ hn₂ h₁ h₂
  have hA := abs_integral_sub_taylor_le_of_bound μ hRm hFm hm₁ hm₂ hmp
  have hB := abs_integral_sub_taylor_le_of_bound ν hRm hFn hn₁ hn₂ hnp
  rw [hT] at hA
  change |F-G| ≤ _
  calc
    _ ≤ |F-T|+|G-T| := abs_sub_le .. |>.trans_eq (by rw [abs_sub_comm T G])
    _ ≤ _ := (add_le_add hA hB).trans_eq (by ring)

end KacLimitSet2611

