import KacLimitSet2611.KacSeriesPolynomialGrowth
import KacLimitSet2611.KacCoreC1Tail

/-! An envelope on coefficients bounds both real derivatives of the
normalized series on a fixed central interval. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

theorem exists_kacSechPowerSeries_unit_derivative_bound :
    ∃ B > (0:ℝ), ∀ (ξ : ℕ → ℝ) (A : ℝ), 0≤A →
      (∀ j, |ξ j|≤A*((j:ℝ)+1)) → ∀ t : ℝ, |t|≤1 →
      |deriv (kacSechPowerSeries ξ) t|≤B*A ∧
      |deriv (deriv (kacSechPowerSeries ξ)) t|≤B*A := by
  let r := 1-Real.exp (-2)
  have hr₀ : 0<r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hr₁ : r<1 := sub_lt_self _ (Real.exp_pos _)
  obtain ⟨M₀,hM₀,h₀⟩ := exists_powerSeries_poly_coefficient_uniform_bound 1 hr₀ hr₁
  obtain ⟨M₁,hM₁,h₁⟩ := exists_powerSeries_poly_coefficient_uniform_bound 2 hr₀ hr₁
  obtain ⟨M₂,hM₂,h₂⟩ := exists_powerSeries_poly_coefficient_uniform_bound 3 hr₀ hr₁
  let B := 1+2*M₀+8*M₁+8*M₂
  refine ⟨B,by unfold B; positivity,?_⟩
  intro ξ A hA hξ t ht
  let η (j : ℕ) := ξ (j+1)*((j:ℝ)+1)
  let ζ (j : ℕ) := η (j+1)*((j:ℝ)+1)
  let P := gaussianPowerSeries ξ
  let Q := gaussianPowerSeries η
  let R := gaussianPowerSeries ζ
  let F := kacSechPowerSeries ξ
  let s (t : ℝ) := (Real.cosh t)⁻¹
  let w := Real.tanh
  let D (t : ℝ) := -(w t)*F t+(s t)^3*Q (w t)
  have hη (j : ℕ) : |η j|≤(2*A)*((j:ℝ)+1)^2 := by
    have h := hξ (j+1)
    simp only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at h
    unfold η
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ)+1)]
    calc
      _ ≤ A*((j:ℝ)+2)*((j:ℝ)+1) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (A*(2*((j:ℝ)+1)))*((j:ℝ)+1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) j]) hA
      _ = _ := by ring
  have hζ (j : ℕ) : |ζ j|≤(8*A)*((j:ℝ)+1)^3 := by
    have h := hη (j+1)
    simp only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at h
    unfold ζ
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ)+1)]
    calc
      _ ≤ (2*A)*((j:ℝ)+2)^2*((j:ℝ)+1) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ ((2*A)*(2*((j:ℝ)+1))^2)*((j:ℝ)+1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) j]) _) (by positivity)
      _ = _ := by ring
  have hP (u : ℝ) : HasDerivAt (P ∘ w) (Q (w u)*(s u)^2) u :=
    (hasDerivAt_powerSeries_of_le_linear hA hξ (Real.abs_tanh_lt_one u)).comp u
      (hasDerivAt_tanh_reciprocal u)
  have hQ (u : ℝ) : HasDerivAt (Q ∘ w) (R (w u)*(s u)^2) u :=
    (hasDerivAt_powerSeries_of_le_polynomial (p:=2) (by positivity : 0≤2*A) hη
      (Real.abs_tanh_lt_one u)).comp u (hasDerivAt_tanh_reciprocal u)
  have hD (u : ℝ) : HasDerivAt F (D u) u := by
    have h := (hasDerivAt_sech_reciprocal u).mul (hP u)
    change HasDerivAt F (-(w u)*s u*P (w u)+s u*(Q (w u)*(s u)^2)) u at h
    convert h using 1
    change -(w u)*(s u*P (w u))+(s u)^3*Q (w u)=_
    ring
  have hDE : deriv F=D := funext (fun u => (hD u).deriv)
  have hDD : deriv D t= (-(s t)^2)*F t+(-(w t))*D t+
      (-(3:ℝ)*w t*(s t)^3)*Q (w t)+(s t)^5*R (w t) := by
    have h := (((hasDerivAt_tanh_reciprocal t).neg).mul (hD t)).add
      (((hasDerivAt_sech_reciprocal t).pow 3).mul (hQ t))
    have hh := h.deriv
    change deriv D t = _ at hh
    rw [hh]
    change (-(s t)^2)*F t+(-(w t))*D t+
      (3*(s t)^2*(-(w t)*s t)*Q (w t)+(s t)^3*(R (w t)*(s t)^2)) = _
    ring
  have hr : |w t|≤r := by simpa only [w,r,mul_one] using abs_tanh_le_one_sub_exp ht
  have hw : |w t|≤1 := (Real.abs_tanh_lt_one _).le
  have hs : 0 ≤ s t := inv_nonneg.mpr (Real.cosh_pos _).le
  have hs₁ : s t ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  have hPow (j : ℕ) : |(s t)^j|≤1 := by
    rw [abs_of_nonneg (pow_nonneg hs _)]
    exact pow_le_one₀ hs hs₁
  have hF₀ : |F t|≤A*M₀ := by
    change |s t*P (w t)|≤_
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs₁).trans
      (h₀ ξ A hA (fun j => by simpa only [pow_one] using hξ j) _ hr)
  have hQ₀ : |Q (w t)|≤(2*A)*M₁ := h₁ η (2*A) (by positivity) hη _ hr
  have hR₀ : |R (w t)|≤(8*A)*M₂ := h₂ ζ (8*A) (by positivity) hζ _ hr
  have hD₀ : |D t|≤A*M₀+(2*A)*M₁ := by
    unfold D
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans hF₀
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hPow _)).trans hQ₀
  have hDD₀ : |deriv D t|≤2*A*M₀+(8*A)*M₁+(8*A)*M₂ := by
    rw [hDD]
    calc
      _ ≤ |(-(s t)^2)*F t|+|(-(w t))*D t|+
          |(-(3:ℝ)*w t*(s t)^3)*Q (w t)|+|(s t)^5*R (w t)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ A*M₀+(A*M₀+(2*A)*M₁)+3*((2*A)*M₁)+(8*A)*M₂ := by
        apply add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · rw [abs_mul,abs_neg]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hPow _)).trans hF₀
        · rw [abs_mul,abs_neg]
          exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans hD₀
        · rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
          have hU : 3*|w t| * |(s t)^3|≤3 := by
            calc
              _ ≤ 3*|w t| := mul_le_of_le_one_right (by positivity) (hPow _)
              _ ≤ _ := mul_le_of_le_one_right (by norm_num) hw
          exact mul_le_mul hU hQ₀ (abs_nonneg _) (by norm_num)
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hPow _)).trans hR₀
      _ = _ := by ring
  change |deriv F t|≤B*A ∧ |deriv (deriv F) t|≤B*A
  rw [hDE]
  unfold B
  constructor
  · exact hD₀.trans (by nlinarith only [hA,mul_nonneg hA hM₀,mul_nonneg hA hM₁,mul_nonneg hA hM₂])
  · exact hDD₀.trans (by nlinarith only [hA])

end KacLimitSet2611

