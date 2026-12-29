import KacLimitSet2611.MatrixBlockSmallBall

/-! The concentration bound rescales to arbitrary positive radii
and is preserved when an independent remainder is added. -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem measureReal_matrixBlockSum_ball_le {m d : ℕ} (hm : 0 < m)
    (ν : Fin (2*m) → Fin d → Measure ℝ) [∀ i j,IsProbabilityMeasure (ν i j)]
    (A : Fin (2*m) → Matrix (Fin d) (Fin d) ℝ) {s r p ρ : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hp : 0 < p) (hp₁ : p≤1) (hρ : 0 < ρ)
    (hnorm : ∀ i (z : Fin d → ℝ), s^2*(∑ j : Fin d,(z j)^2) ≤
      ∑ j : Fin d,((A i *ᵥ z) j)^2)
    (hν : ∀ i j a, (ν i j).real (Icc (a-r) (a+r))≤1-p) (a : Fin d → ℝ) :
    (Measure.infinitePi (fun i => Measure.infinitePi (ν i))).real
      {x | (∑ j : Fin d,(matrixBlockSum A x j-a j)^2)≤ρ^2} ≤
      Real.exp (1/2)*
        ((20/(1-Real.exp (-(1/4:ℝ))))*(1+ρ/(s*r))/Real.sqrt ((m:ℝ)*p))^d := by
  let c := ρ⁻¹
  let B (i : Fin (2*m)) := c • A i
  let b : Fin d → ℝ := c • a
  let u := c*s
  have hc : 0 < c := inv_pos.mpr hρ
  have hu : 0 < u := mul_pos hc hs
  have hB (i : Fin (2*m)) (z : Fin d → ℝ) : B i *ᵥ z=c • (A i *ᵥ z) :=
    Matrix.smul_mulVec _ _ _
  have hnorm' (i : Fin (2*m)) (z : Fin d → ℝ) :
      u^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,((B i *ᵥ z) j)^2 := by
    simp only [hB,Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (hnorm i z) (sq_nonneg c)
    simpa only [u,mul_pow,mul_assoc] using h
  have hscale (x : Fin (2*m) → Fin d → ℝ) :
      matrixBlockSum B x=c • matrixBlockSum A x := by
    simp only [matrixBlockSum,hB,Finset.smul_sum]
  have hC : c^2*ρ^2=1 := by rw [←mul_pow,show c*ρ=1 from inv_mul_cancel₀ hρ.ne',one_pow]
  have he : {x | (∑ j : Fin d,(matrixBlockSum A x j-a j)^2)≤ρ^2} =
      {x | (∑ j : Fin d,(matrixBlockSum B x j-b j)^2)≤1} := by
    ext x
    simp only [Set.mem_setOf_eq,hscale,Pi.smul_apply,b,smul_eq_mul,←mul_sub,mul_pow,←Finset.mul_sum]
    rw [←hC]
    exact (mul_le_mul_iff_right₀ (pow_pos hc 2)).symm
  rw [he]
  have h := measureReal_matrixBlockSum_unit_ball_le hm ν B hu hr hp hp₁ hnorm' hν b
  have hh : 1/(u*r)=ρ/(s*r) := by
    unfold u c
    field_simp [hρ.ne',hs.ne',hr.ne']
  simpa only [hh] using h

theorem measureReal_shifted_matrixBlockSum_ball_le {m d : ℕ} (hm : 0 < m)
    (ν : Fin (2*m) → Fin d → Measure ℝ) [∀ i j,IsProbabilityMeasure (ν i j)]
    (W : Measure (Fin d → ℝ)) [IsProbabilityMeasure W]
    (A : Fin (2*m) → Matrix (Fin d) (Fin d) ℝ) {s r p ρ : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hp : 0 < p) (hp₁ : p≤1) (hρ : 0 < ρ)
    (hnorm : ∀ i (z : Fin d → ℝ), s^2*(∑ j : Fin d,(z j)^2) ≤
      ∑ j : Fin d,((A i *ᵥ z) j)^2)
    (hν : ∀ i j a, (ν i j).real (Icc (a-r) (a+r))≤1-p) (a : Fin d → ℝ) :
    (W.prod (Measure.infinitePi (fun i => Measure.infinitePi (ν i)))).real
      {x | (∑ j : Fin d,(x.1 j+matrixBlockSum A x.2 j-a j)^2)≤ρ^2} ≤
      Real.exp (1/2)*
        ((20/(1-Real.exp (-(1/4:ℝ))))*(1+ρ/(s*r))/Real.sqrt ((m:ℝ)*p))^d := by
  let μ := Measure.infinitePi (fun i => Measure.infinitePi (ν i))
  let E : Set ((Fin d → ℝ) × (Fin (2*m) → Fin d → ℝ)) :=
    {x | (∑ j : Fin d,(x.1 j+matrixBlockSum A x.2 j-a j)^2)≤ρ^2}
  let B := Real.exp (1/2)*
    ((20/(1-Real.exp (-(1/4:ℝ))))*(1+ρ/(s*r))/Real.sqrt ((m:ℝ)*p))^d
  have hB : 0 ≤ B := by
    have hden : 0 < 1-Real.exp (-(1/4:ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold B
    positivity
  have hE : MeasurableSet E := by
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_sum
    intro j _
    have h₁ := (measurable_pi_apply j).comp
      (measurable_fst : Measurable (Prod.fst : (Fin d → ℝ) × (Fin (2*m) → Fin d → ℝ) → (Fin d → ℝ)))
    have h₂ := ((measurable_pi_apply j).comp (measurable_matrixBlockSum A)).comp
      (measurable_snd : Measurable (Prod.snd : (Fin d → ℝ) × (Fin (2 * m) → Fin d → ℝ) → (Fin (2 * m) → Fin d → ℝ)))
    exact ((h₁.add h₂).sub_const _).pow_const 2
  have he (w : Fin d → ℝ) : Prod.mk w ⁻¹' E =
      {x | (∑ j : Fin d,(matrixBlockSum A x j-(a-w) j)^2)≤ρ^2} := by
    ext x
    change (∑ j : Fin d,(w j+matrixBlockSum A x j-a j)^2)≤ρ^2 ↔ _
    simp only [Set.mem_setOf_eq,Pi.sub_apply]
    have h : (∑ j : Fin d,(w j+matrixBlockSum A x j-a j)^2) =
        ∑ j : Fin d,(matrixBlockSum A x j-(a j-w j))^2 := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h]
  have hh : (W.prod μ) E ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply hE]
    calc
      _ ≤ ∫⁻ _ : Fin d → ℝ, ENNReal.ofReal B ∂W := by
        apply lintegral_mono
        intro w
        change μ (Prod.mk w ⁻¹' E) ≤ _
        rw [he]
        have h := measureReal_matrixBlockSum_ball_le hm ν A hs hr hp hp₁ hρ hnorm hν (a-w)
        have hf := ENNReal.ofReal_le_ofReal h
        simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hf
      _ = _ := by simp
  change ((W.prod μ) E).toReal≤B
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hB)

end KacLimitSet2611
