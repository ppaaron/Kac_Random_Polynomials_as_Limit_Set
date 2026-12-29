import KacFiniteMomentLimitSet.PolynomialExpDominance

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem eventually_geometric_block_tail_rate
    {K M a c b p₀ γ A : ℝ} (hK : 0 < K) (hM : 1 ≤ M)
    (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hp : 0 < p₀)
    (hγ : γ < a) (hDecay : 2 * b < c) (hA : 0 < A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ h d : ℝ, H ≤ h → 0 ≤ d →
      let p := p₀ * Real.exp (-b * d)
      M * Real.exp (-(p * Real.exp (-γ * h) /
        (4 * (K * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d))))) ≤
          Real.exp (-(A * ((h + 1 + d) / p))) := by
  let δ := min (a - γ) (c - 2 * b)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hγ) (sub_pos.mpr hDecay)
  let C := (4 * K / p₀) * (Real.log M + A / p₀)
  have hLogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨H, hH, hDom⟩ := exists_exp_dominates_shifted_power hC hδ 2
  refine ⟨H, hH, ?_⟩
  intro h d hLarge hd
  dsimp only
  let s := h + d
  have hh : 1 ≤ h := hH.trans hLarge
  have hS : H ≤ s := by dsimp only [s]; linarith only [hLarge, hd]
  have hDom' := hDom s hS
  have hExponent : δ * s ≤ (a - γ) * h + (c - 2 * b) * d := by
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (a - γ) (c - 2 * b)) (show 0 ≤ h by linarith only [hh])
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right (a - γ) (c - 2 * b)) hd
    dsimp only [δ, s]
    linarith only [h₁, h₂]
  have hDom'' : C * (1 + s) ^ 2 ≤ Real.exp ((a - γ) * h + (c - 2 * b) * d) :=
    hDom'.trans (Real.exp_le_exp.mpr hExponent)
  have hPoly : (4 * K / p₀) * (h + 1) * (Real.log M + (A / p₀) * (h + 1 + d)) ≤ C * (1 + s) ^ 2 := by
    have hs₁ : h + 1 ≤ 1 + s := by dsimp only [s]; linarith only [hd]
    have hsOne : 1 ≤ 1 + s := by dsimp only [s]; linarith only [hh, hd]
    have hLog : Real.log M ≤ Real.log M * (1 + s) := by
      nlinarith only [mul_le_mul_of_nonneg_left hsOne hLogM]
    have hSum : Real.log M + (A / p₀) * (h + 1 + d) ≤ (Real.log M + A / p₀) * (1 + s) := by
      dsimp only [s] at *
      nlinarith only [hLog]
    dsimp only [C]
    calc
      _ ≤ (4 * K / p₀) * (1 + s) * ((Real.log M + A / p₀) * (1 + s)) := by gcongr
      _ = _ := by ring
  have hMain : (4 * K / p₀) * (h + 1) * (Real.log M + (A / p₀) * (h + 1 + d)) ≤
      Real.exp ((a - γ) * h + (c - 2 * b) * d) := hPoly.trans hDom''
  have hED : 1 ≤ Real.exp (b * d) := Real.one_le_exp_iff.mpr (mul_nonneg hb.le hd)
  have hScaled : Real.log M + A * ((h + 1 + d) / (p₀ * Real.exp (-b * d))) ≤
      (p₀ * Real.exp (-b * d)) * Real.exp (-γ * h) /
        (4 * (K * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d))) := by
    have hRatio : Real.log M + (A / p₀) * (h + 1 + d) ≤
        (p₀ / (4 * K * (h + 1))) * Real.exp ((a - γ) * h + (c - 2 * b) * d) := by
      rw [show (p₀ / (4 * K * (h + 1))) * Real.exp ((a - γ) * h + (c - 2 * b) * d) =
        (p₀ * Real.exp ((a - γ) * h + (c - 2 * b) * d)) / (4 * K * (h + 1)) by ring]
      apply (le_div_iff₀ (show 0 < 4 * K * (h + 1) by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left hMain hp.le
      convert h using 1 <;> field_simp [hp.ne'] <;> ring
    have hMul := mul_le_mul_of_nonneg_right hRatio (Real.exp_pos (b * d)).le
    have hLogScaled : Real.log M ≤ Real.log M * Real.exp (b * d) := by
      nlinarith only [mul_le_mul_of_nonneg_left hED hLogM]
    have hE : Real.exp ((a - γ) * h + (c - 2 * b) * d) =
        Real.exp (a * h) * Real.exp (c * d) /
          (Real.exp (b * d) * Real.exp (b * d) * Real.exp (γ * h)) := by
      simp_rw [← Real.exp_add]
      rw [← Real.exp_sub]
      congr 1
      ring
    have hAlgebra : ((p₀ / (4 * K * (h + 1))) * Real.exp ((a - γ) * h + (c - 2 * b) * d)) * Real.exp (b * d) =
        (p₀ * Real.exp (-b * d)) * Real.exp (-γ * h) /
          (4 * (K * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d))) := by
      rw [hE]
      simp only [neg_mul, Real.exp_neg]
      field_simp [hK.ne', (show h + 1 ≠ 0 by linarith only [hh]),
        (Real.exp_pos (b * d)).ne', (Real.exp_pos (a * h)).ne', (Real.exp_pos (c * d)).ne', (Real.exp_pos (γ * h)).ne']
      <;> ring
    rw [hAlgebra] at hMul
    have hTarget : A * ((h + 1 + d) / (p₀ * Real.exp (-b * d))) =
        ((A / p₀) * (h + 1 + d)) * Real.exp (b * d) := by
      rw [neg_mul, Real.exp_neg]
      field_simp [hp.ne', (Real.exp_pos (b * d)).ne']
    rw [hTarget]
    nlinarith only [hMul, hLogScaled]
  calc
    _ = Real.exp (Real.log M -
        ((p₀ * Real.exp (-b * d)) * Real.exp (-γ * h) /
          (4 * (K * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d))))) := by
      rw [Real.exp_sub, Real.exp_log (zero_lt_one.trans_le hM), Real.exp_neg]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hScaled])

end KacFiniteMomentLimitSet
