import KacLimitSet2611.ReflectedRadialPotential
import KacLimitSet2611.LogPowerIncrementTaylor

/-! A pointwise Lyapunov increment estimate before averaging the iid noise. -/
open Set

namespace KacLimitSet2611

theorem lindleyPotential_step_le_quadratic {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w z : ℝ × ℝ),
      let Q := lindleyRadius w
      let c := Q^(-a)
      lindleyPotential a (reflectedNoiseStep w z)-lindleyPotential a w ≤
        ((1+c*a)/Q)*(-2*pairDot w z+pairSqLength z) -
          (2*(1+c*a*(a+1))/Q^2)*(pairDot w z)^2 +
          (C/Q^(1+γ/2))*(Real.sqrt (pairSqLength z))^(2+γ) := by
  obtain ⟨C,hC,hTaylor⟩ := logPowerIncrement_le_quadratic ha hγ hγ₁
  refine ⟨C,hC,?_⟩
  intro w z
  let Q := lindleyRadius w
  let c := Q^(-a)
  let A := -2*pairDot w z/Q
  let t := Real.sqrt (pairSqLength z)/Real.sqrt Q
  have hQ : 1 ≤ Q := one_le_lindleyRadius w
  have hQ0 : 0 < Q := lindleyRadius_pos w
  have hqs : 0 < Real.sqrt Q := Real.sqrt_pos_of_pos hQ0
  have hc : c ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.rpow_nonneg hQ0.le _,?_⟩
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      (show 0 < (1:ℝ) by norm_num) hQ (neg_nonpos.mpr ha)
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hqs.le
  have htsq : t^2 = pairSqLength z/Q := by
    simp only [t,div_pow,Real.sq_sqrt (pairSqLength_nonneg z),Real.sq_sqrt hQ0.le]
  have hBigRadius : lindleyRadius (w-z) = Q*(1+A+t^2) := by
    rw [lindleyRadius_sub,htsq]
    dsimp [A]
    field_simp
    rfl
  have hx : 0 < 1+A+t^2 := by
    have h := lindleyRadius_pos (w-z)
    rw [hBigRadius] at h
    exact pos_of_mul_pos_right h hQ0.le
  have hAbs : |A| ≤ 2*t := by
    have hw : Real.sqrt (pairSqLength w) ≤ Real.sqrt Q := by
      apply Real.sqrt_le_sqrt
      dsimp [Q,lindleyRadius]
      linarith
    have hdot := (abs_pairDot_le_sqrt w z).trans
      (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
    have hdiv : Real.sqrt Q * Real.sqrt (pairSqLength z) / Q =
        Real.sqrt (pairSqLength z) / Real.sqrt Q := by
      apply (div_eq_div_iff hQ0.ne' hqs.ne').mpr
      rw [mul_right_comm,← sq,Real.sq_sqrt hQ0.le,mul_comm]
    dsimp [A,t]
    rw [abs_div,abs_of_pos hQ0,abs_mul,show |(-2:ℝ)|=2 by norm_num,mul_div_assoc]
    rw [← hdiv]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdot hQ0.le) (by norm_num)
  have hratio : lindleyPotential a (w-z)-lindleyPotential a w =
      logPowerIncrement a c (1+A+t^2) := by
    unfold lindleyPotential logPowerIncrement
    change 1+Real.log (lindleyRadius (w-z))-lindleyRadius (w-z)^(-a) -
      (1+Real.log Q-Q^(-a)) = _
    rw [hBigRadius,Real.log_mul hQ0.ne' hx.ne',Real.mul_rpow hQ0.le hx.le]
    dsimp [c]
    ring
  have hpow : t^(2+γ) = (Real.sqrt (pairSqLength z))^(2+γ)/Q^(1+γ/2) := by
    dsimp [t]
    rw [Real.div_rpow (Real.sqrt_nonneg _) hqs.le,Real.sqrt_eq_rpow Q,
      ← Real.rpow_mul hQ0.le,show (1/2:ℝ)*(2+γ)=1+γ/2 by ring]
  change lindleyPotential a (reflectedNoiseStep w z)-lindleyPotential a w ≤
    ((1+c*a)/Q)*(-2*pairDot w z+pairSqLength z) -
      (2*(1+c*a*(a+1))/Q^2)*(pairDot w z)^2 +
      (C/Q^(1+γ/2))*(Real.sqrt (pairSqLength z))^(2+γ)
  calc
    _ ≤ lindleyPotential a (w-z)-lindleyPotential a w :=
      sub_le_sub_right (lindleyPotential_reflection_le_unclipped ha w z) _
    _ = logPowerIncrement a c (1+A+t^2) := hratio
    _ ≤ _ := (hTaylor c t A hc ht hAbs hx).trans_eq (by
      rw [htsq,hpow]
      dsimp [A]
      ring)

end KacLimitSet2611

