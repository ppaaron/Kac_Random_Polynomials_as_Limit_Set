import KacSecondMomentLimitSet.EndpointSpatialParameters

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def endpointRootThreshold (B ε T : ℝ) : ℕ :=
  ⌈ε * T / (2 * (endpointSpatialCount B T : ℝ))⌉₊

noncomputable def endpointAnchorDimension (B : ℝ) (C : ℕ) (T : ℝ) : ℕ := C * endpointSpatialCount B T + 2

theorem endpointSpatialCount_pos (B T : ℝ) : 0 < (endpointSpatialCount B T : ℝ) := by
  exact Nat.cast_pos.mpr (Nat.zero_lt_succ _)

theorem endpointAnchorDimension_div_rpow_zero {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (C : ℕ) :
    Tendsto (fun T : ℝ => (endpointAnchorDimension B C T : ℝ) / T ^ η) atTop (𝓝 0) := by
  have hJ := (endpointSpatialCount_div_rpow_zero hB hη).const_mul (C : ℝ)
  have hConst : Tendsto (fun T : ℝ => (2 : ℝ) / T ^ η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hη)
  convert hJ.add hConst using 1
  · funext T
    simp only [endpointAnchorDimension, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · norm_num

theorem endpointRootThreshold_div_zero {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    Tendsto (fun T : ℝ => (endpointRootThreshold B ε T : ℝ) / T) atTop (𝓝 0) := by
  have hJTop := (endpointSpatialCount_cast_tendsto hB).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hFirst : Tendsto (fun T : ℝ => ε / (2 * (endpointSpatialCount B T : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hJTop
  have hUpper : Tendsto (fun T : ℝ => ε / (2 * (endpointSpatialCount B T : ℝ)) + 1 / T) atTop (𝓝 0) := by
    simpa only [add_zero] using hFirst.add (tendsto_const_nhds.div_atTop tendsto_id)
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg (Nat.cast_nonneg _) hT
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hJ := endpointSpatialCount_pos B T
    have hCeil := (Nat.ceil_lt_add_one (show 0 ≤ ε * T / (2 * (endpointSpatialCount B T : ℝ)) by positivity)).le
    have hh := div_le_div_of_nonneg_right hCeil hT.le
    exact hh.trans_eq (by field_simp [hJ.ne', hT.ne'] <;> ring)

theorem endpointRootThreshold_lower_rpow {B ε κ : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hκ : κ < 1) :
    ∀ᶠ T : ℝ in atTop, T ^ κ ≤ (endpointRootThreshold B ε T : ℝ) := by
  have hJ := endpointSpatialCount_div_rpow_zero hB (sub_pos.mpr hκ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hJ.eventually
    (eventually_le_nhds (half_pos hε))] with T hT hRatio
  have hJPos := endpointSpatialCount_pos B T
  have hJBound := (div_le_iff₀ (Real.rpow_pos_of_pos hT (1 - κ))).mp hRatio
  have hProduct := mul_le_mul_of_nonneg_right hJBound
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hT.le κ))
  have hIdentity : ((ε / 2) * T ^ (1 - κ)) * (2 * T ^ κ) = ε * T := by
    rw [show ((ε / 2) * T ^ (1 - κ)) * (2 * T ^ κ) = ε * (T ^ (1 - κ) * T ^ κ) by ring,
      ← Real.rpow_add hT, show (1 - κ) + κ = (1 : ℝ) by ring, Real.rpow_one]
  rw [hIdentity] at hProduct
  have hBase : T ^ κ ≤ ε * T / (2 * (endpointSpatialCount B T : ℝ)) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (endpointSpatialCount B T : ℝ))).mpr
    nlinarith only [hProduct]
  exact hBase.trans (Nat.le_ceil _)

theorem endpointRootThreshold_total_le {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (endpointSpatialCount B T : ℝ) * (endpointRootThreshold B ε T : ℝ) ≤ ε * T := by
  have hJ : Tendsto (fun T : ℝ => (endpointSpatialCount B T : ℝ) / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using endpointSpatialCount_div_rpow_zero hB (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hJ.eventually (eventually_le_nhds (half_pos hε))] with T hT hRatio
  have hJPos := endpointSpatialCount_pos B T
  have hJBound := (div_le_iff₀ hT).mp hRatio
  have hCeil := (Nat.ceil_lt_add_one (show 0 ≤ ε * T / (2 * (endpointSpatialCount B T : ℝ)) by positivity)).le
  have hProduct := mul_le_mul_of_nonneg_left hCeil hJPos.le
  have hIdentity : (endpointSpatialCount B T : ℝ) * (ε * T / (2 * (endpointSpatialCount B T : ℝ)) + 1) =
      ε * T / 2 + (endpointSpatialCount B T : ℝ) := by field_simp [hJPos.ne'] <;> ring
  rw [hIdentity] at hProduct
  dsimp only [endpointRootThreshold]
  linarith only [hProduct, hJBound]

theorem endpoint_threshold_dimension_product {B ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (C : ℕ) :
    (ε * (C : ℝ) / 2) * T ≤
      (endpointRootThreshold B ε T : ℝ) * (endpointAnchorDimension B C T : ℝ) := by
  have hJ := endpointSpatialCount_pos B T
  have hCeil := Nat.le_ceil (ε * T / (2 * (endpointSpatialCount B T : ℝ)))
  have hDimension : (C : ℝ) * (endpointSpatialCount B T : ℝ) ≤ (endpointAnchorDimension B C T : ℝ) := by
    simp only [endpointAnchorDimension, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hProduct := mul_le_mul hCeil hDimension (by positivity) (Nat.cast_nonneg (endpointRootThreshold B ε T))
  exact (show (ε * (C : ℝ) / 2) * T =
      (ε * T / (2 * (endpointSpatialCount B T : ℝ))) * ((C : ℝ) * (endpointSpatialCount B T : ℝ)) by
    field_simp [hJ.ne'] <;> ring).trans_le hProduct

end KacSecondMomentLimitSet
