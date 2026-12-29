import KacFiniteMomentLimitSet.FilteredLogJetScale
import KacFiniteMomentLimitSet.FiniteExponentFilterBounds
import KacLimitSet2611.KacLogJetScaleBounds

set_option autoImplicit false

open KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def filteredNormalizedDerivativeWeight (E F : Finset ℕ) (t : ℝ) (q i : ℕ) : ℝ :=
  (finiteExponentFilter E).eval (i : ℝ) * kacLogDerivativeWeight t q i /
    filteredLogDerivativeScale (finiteExponentFilter E) F t q

theorem inverse_lattice_sqrt_le {t ℓ : ℝ} (ht : 0 < t) (hℓ : 0 < ℓ) (hStep : 1 / 2 ≤ t * ℓ) :
    (Real.sqrt ℓ)⁻¹ ≤ Real.sqrt (2 * t) := by
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hℓ)).mpr
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).mp
  rw [one_pow, mul_pow, Real.sq_sqrt (show 0 ≤ 2 * t by positivity), Real.sq_sqrt hℓ.le]
  nlinarith only [hStep]

set_option maxHeartbeats 1800000 in
theorem filtered_low_weight_large_index
    (E F : Finset ℕ) {t R ℓ H : ℝ} (ht : 0 < t) (hR : 0 < R) (hℓ : 0 < ℓ)
    (hStep : 1 / 2 ≤ t * ℓ) (hH : 0 ≤ H) {q : ℕ} (hOrder : 2 * (q : ℝ) ≤ H)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8)
    (hScale : Real.sqrt ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp (H / 8))
    (i : ℕ) (hIndex : 8 * H ≤ t * (i : ℝ)) :
    |filteredNormalizedDerivativeWeight E F t q i| ≤ Real.sqrt (2 * t) * Real.exp (-t * (i : ℝ) / 4) := by
  let A := filterAmplitudeScale E R
  let S := filteredLogDerivativeScale (finiteExponentFilter E) F t q
  let x := t * (i : ℝ)
  have hA : 0 < A := filterAmplitudeScale_pos E hR
  have hPeak : 0 < kacLogDerivativePeak q := kacLogDerivativePeak_pos q
  have hRoot : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have hWeight : 0 ≤ kacLogDerivativeWeight t q i := by unfold kacLogDerivativeWeight; positivity
  have hFilter : |(finiteExponentFilter E).eval (i : ℝ)| ≤ A * Real.exp (x / 8) := by
    have h := finiteExponentFilter_global_exponential_growth E hR (Nat.cast_nonneg i)
    have hSlopeI := mul_le_mul_of_nonneg_right hSlope (Nat.cast_nonneg i)
    rw [div_mul_eq_mul_div, mul_div_assoc] at hSlopeI
    have hExp : (E.card : ℝ) * ((i : ℝ) / R) ≤ x / 8 := by
      dsimp only [x]
      nlinarith only [hSlopeI]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hA.le)
  have hPower : x ^ q = (2 : ℝ) ^ q * (x / 2) ^ q := by rw [← mul_pow]; congr 1; ring
  have hExponentSplit : Real.exp (x / 8) * Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-3 * x / 8) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hSaddle := logDerivativeWeight_scaled_le_peak_mul_exp (q := q) (x := x / 2)
    (by dsimp only [x]; nlinarith only [hOrder, hIndex, hH])
  have hNumerator : t ^ q * |(finiteExponentFilter E).eval (i : ℝ)| * kacLogDerivativeWeight t q i ≤
      A * kacLogDerivativePeak q * (2 : ℝ) ^ q * Real.exp (-x / 2) := by
    calc
      _ = |(finiteExponentFilter E).eval (i : ℝ)| * (x ^ q * Real.exp (-x)) := by
        rw [show t ^ q * |(finiteExponentFilter E).eval (i : ℝ)| * kacLogDerivativeWeight t q i =
          |(finiteExponentFilter E).eval (i : ℝ)| * (t ^ q * kacLogDerivativeWeight t q i) by ring,
          pow_mul_logDerivativeWeight]
      _ ≤ (A * Real.exp (x / 8)) * (x ^ q * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_right hFilter (by dsimp only [x]; positivity)
      _ = (A * (2 : ℝ) ^ q) * ((x / 2) ^ q * Real.exp (-(x / 2))) * Real.exp (-3 * x / 8) := by
        rw [hPower]
        calc
          _ = (A * (2 : ℝ) ^ q * (x / 2) ^ q) * (Real.exp (x / 8) * Real.exp (-x)) := by ring
          _ = _ := by rw [hExponentSplit]; ring
      _ ≤ (A * (2 : ℝ) ^ q) * (kacLogDerivativePeak q * Real.exp (-(x / 2) / 4)) * Real.exp (-3 * x / 8) := by
        gcongr
      _ = _ := by
        rw [show (A * (2 : ℝ) ^ q) * (kacLogDerivativePeak q * Real.exp (-(x / 2) / 4)) * Real.exp (-3 * x / 8) =
          (A * kacLogDerivativePeak q * (2 : ℝ) ^ q) *
            (Real.exp (-(x / 2) / 4) * Real.exp (-3 * x / 8)) by ring, ← Real.exp_add]
        congr 1
        apply congrArg Real.exp
        ring
  have hRatio : A * kacLogDerivativePeak q / (t ^ q * S) ≤ Real.exp (H / 8) / Real.sqrt ℓ := by
    apply (div_le_div_iff₀ (mul_pos (pow_pos ht q) hS) hRoot).mpr
    nlinarith only [hScale]
  have hTwo : (2 : ℝ) ^ q ≤ Real.exp (q : ℝ) := by
    have hBase : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hBase q
  have hExpBound : H / 8 + (q : ℝ) - x / 2 ≤ -x / 4 := by dsimp only [x]; nlinarith only [hOrder, hIndex, hH]
  calc
    _ = (t ^ q * |(finiteExponentFilter E).eval (i : ℝ)| * kacLogDerivativeWeight t q i) / (t ^ q * S) := by
      rw [filteredNormalizedDerivativeWeight, abs_div, abs_mul, abs_of_nonneg hWeight, abs_of_pos hS]
      dsimp only [S]
      field_simp [pow_ne_zero q ht.ne', hS.ne']
    _ ≤ (A * kacLogDerivativePeak q * (2 : ℝ) ^ q * Real.exp (-x / 2)) / (t ^ q * S) :=
      div_le_div_of_nonneg_right hNumerator (by positivity)
    _ = (A * kacLogDerivativePeak q / (t ^ q * S)) * (2 : ℝ) ^ q * Real.exp (-x / 2) := by ring
    _ ≤ (Real.exp (H / 8) / Real.sqrt ℓ) * Real.exp (q : ℝ) * Real.exp (-x / 2) := by
      gcongr
    _ = (Real.sqrt ℓ)⁻¹ * Real.exp (H / 8 + (q : ℝ) - x / 2) := by
      rw [show (Real.exp (H / 8) / Real.sqrt ℓ) * Real.exp (q : ℝ) * Real.exp (-x / 2) =
        (Real.sqrt ℓ)⁻¹ * (Real.exp (H / 8) * Real.exp (q : ℝ) * Real.exp (-x / 2)) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      congr 1
      ring
    _ ≤ Real.sqrt (2 * t) * Real.exp (-x / 4) :=
      mul_le_mul (inverse_lattice_sqrt_le ht hℓ hStep) (Real.exp_le_exp.mpr hExpBound)
        (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [x]; rw [neg_mul]

end KacFiniteMomentLimitSet
