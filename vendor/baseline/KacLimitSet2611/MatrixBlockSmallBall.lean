import KacLimitSet2611.MatrixBlockCharacteristic
import KacLimitSet2611.MatrixEvenCharacteristicMoment
import KacLimitSet2611.FiniteProductHolder

/-! Gaussian smoothing and even replication give a multivariate
concentration bound for the sum of independent well-conditioned blocks. -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem measureReal_matrixBlockSum_unit_ball_le {m d : ℕ} (hm : 0 < m)
    (ν : Fin (2*m) → Fin d → Measure ℝ) [∀ i j,IsProbabilityMeasure (ν i j)]
    (A : Fin (2*m) → Matrix (Fin d) (Fin d) ℝ) {s r p : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hp : 0 < p) (hp₁ : p≤1)
    (hnorm : ∀ i (z : Fin d → ℝ), s^2*(∑ j : Fin d,(z j)^2) ≤
      ∑ j : Fin d,((A i *ᵥ z) j)^2)
    (hν : ∀ i j a, (ν i j).real (Icc (a-r) (a+r))≤1-p) (a : Fin d → ℝ) :
    (Measure.infinitePi (fun i => Measure.infinitePi (ν i))).real
      {x | (∑ j : Fin d,(matrixBlockSum A x j-a j)^2)≤1} ≤
      Real.exp (1/2)*
        ((20/(1-Real.exp (-(1/4:ℝ))))*(1+1/(s*r))/Real.sqrt ((m:ℝ)*p))^d := by
  let k := 2*m
  let μ (i : Fin k) := Measure.infinitePi (ν i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun _ => inferInstance
  let ρ := Measure.infinitePi μ
  let γ := standardGaussianFinProduct d
  let B := (20/(1-Real.exp (-(1/4:ℝ))))*(1+1/(s*r))/Real.sqrt ((m:ℝ)*p)
  let f (i : Fin k) (t : Fin d → ℝ) := ‖finFourierTransform (μ i) (fun z => A i *ᵥ z) t‖
  have hk : 0 < k := by unfold k; omega
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hB : 0 ≤ B := by
    have hden := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : -(1/4:ℝ)<0))
    unfold B
    exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) hden.le) (by positivity)) (Real.sqrt_nonneg _)
  have hf (i : Fin k) : Measurable (f i) :=
    (measurable_finFourierTransform (μ i) (measurable_matrix_mulVec_real (A i))).norm
  have h0 (i : Fin k) (t : Fin d → ℝ) : 0≤f i t := norm_nonneg _
  have h1 (i : Fin k) (t : Fin d → ℝ) : f i t≤1 :=
    norm_finFourierTransform_le_one _ _ _
  have he (i : Fin k) : (∫ t,(f i t)^k ∂γ)≤B^d :=
    integral_finFourierTransform_matrix_even_pow_le hm (ν i) (A i) hs hr hp hp₁ (hnorm i) (hν i)
  have he₀ (i : Fin k) : 0≤∫ t,(f i t)^k ∂γ := integral_nonneg (fun t => pow_nonneg (h0 i t) _)
  have hH := integral_fin_prod_le_pow_integral_product (μ:=γ) hk f hf h0 h1
  have hH' : (∫ t, ∏ i : Fin k,f i t ∂γ)≤B^d := by
    refine hH.trans ?_
    calc
      _ ≤ ∏ _ : Fin k,(B^d)^((k:ℝ)⁻¹) :=
        Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (he₀ i) _)
          (fun i _ => Real.rpow_le_rpow (he₀ i) (he i) (inv_nonneg.mpr hk₀.le))
      _ = _ := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        rw [←Real.rpow_natCast,←Real.rpow_mul (pow_nonneg hB _),inv_mul_cancel₀ hk₀.ne',Real.rpow_one]
  have hchar (t : Fin d → ℝ) :
      ‖finFourierTransform ρ (matrixBlockSum A) t‖=∏ i : Fin k,f i t := by
    unfold ρ
    rw [finFourierTransform_matrixBlockSum,norm_prod]
  have h := measureReal_fin_ball_le_gaussian_smoothing (μ:=ρ) (measurable_matrixBlockSum A) a
  simp only [hchar] at h
  exact h.trans (mul_le_mul_of_nonneg_left hH' (Real.exp_pos _).le)

end KacLimitSet2611
