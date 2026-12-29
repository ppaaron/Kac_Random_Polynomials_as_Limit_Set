import KacLimitSet2611.GaussianCenteredVariance
import KacLimitSet2611.ChernoffUpper

/-! The centered stationary Gaussian count satisfies a strong law as the
window length grows. A linear variance bound suffices along square lengths. -/
open MeasureTheory Set Filter
open scoped Topology

namespace KacLimitSet2611

private theorem centered_count_chebyshev {C L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hi : Integrable (fun ω => (gaussianCenteredZeroCount L ω-L/Real.pi)^2) gaussianCoefficientMeasure)
    (hvar : (∫ ω, (gaussianCenteredZeroCount L ω-L/Real.pi)^2 ∂gaussianCoefficientMeasure) ≤ C*L) :
    gaussianCoefficientMeasure.real {ω | δ < |gaussianCenteredZeroCount L ω/L - 1/Real.pi|} ≤
      (C/δ^2)/L := by
  let f (ω : ℕ → ℝ) := (gaussianCenteredZeroCount L ω-L/Real.pi)^2
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun ω => sq_nonneg (gaussianCenteredZeroCount L ω-L/Real.pi))) hi ((δ*L)^2)
  have hsub : {ω | δ < |gaussianCenteredZeroCount L ω/L - 1/Real.pi|} ⊆
      {ω | (δ*L)^2 ≤ f ω} := by
    intro ω hω
    change δ < |gaussianCenteredZeroCount L ω/L - 1/Real.pi| at hω
    have he : gaussianCenteredZeroCount L ω/L - 1/Real.pi =
        (gaussianCenteredZeroCount L ω-L/Real.pi)/L := by field_simp
    rw [he,abs_div,abs_of_pos hL,lt_div_iff₀ hL] at hω
    change (δ*L)^2 ≤ (gaussianCenteredZeroCount L ω-L/Real.pi)^2
    rw [←sq_abs (gaussianCenteredZeroCount L ω-L/Real.pi)]
    exact pow_le_pow_left₀ (mul_nonneg hδ.le hL.le) hω.le _
  have hdiv : gaussianCoefficientMeasure.real {ω | (δ*L)^2 ≤ f ω} ≤ C*L/(δ*L)^2 :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm ((δ*L)^2)] using h.trans hvar)
  refine (measureReal_mono hsub).trans (hdiv.trans_eq ?_)
  field_simp

private theorem ae_gaussianCenteredZeroCount_strong_law_squares :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, Tendsto
      (fun k : ℕ => gaussianCenteredZeroCount ((k:ℝ)^2) ω/(k:ℝ)^2) atTop (𝓝 (1/Real.pi)) := by
  obtain ⟨C,hC,hvar⟩ := exists_gaussianCenteredZeroCount_linear_variance
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  let E (j k : ℕ) :=
    {ω | δ j < |gaussianCenteredZeroCount ((k:ℝ)^2) ω/(k:ℝ)^2 - 1/Real.pi|}
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hs (j : ℕ) : Summable (fun k => gaussianCoefficientMeasure.real (E j k)) := by
    have hsum : Summable (fun k : ℕ => ((k:ℝ)^2)⁻¹) := by
      have he (k : ℕ) : (k:ℝ)^(-2:ℝ)=((k:ℝ)^2)⁻¹ := by
        rw [show (-2:ℝ)= -(2:ℝ) by ring,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two]
      simpa only [he] using Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)
    apply (hsum.mul_left (C/(δ j)^2)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have hk₀ : 0 < (k:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (by omega)) _
    obtain ⟨hi,hb⟩ := hvar _ hk₀
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,←div_eq_mul_inv]
    exact centered_count_chebyshev hk₀ (hδ j) hi hb
  have h := ae_all_iff.mpr (fun j => ae_eventually_notMem_of_summable_measureReal (hs j))
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j] with k hk
  rw [Real.dist_eq]
  exact (le_of_not_gt hk).trans_lt hj

private theorem tendsto_square_succ_ratio :
    Tendsto (fun k : ℕ => ((k:ℝ)+1)^2/(k:ℝ)^2) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun k : ℕ => (1+(k:ℝ)⁻¹)^2) atTop (𝓝 1) := by
    simpa only [add_zero,one_pow,Function.comp_apply] using
      (tendsto_const_nhds (x := (1:ℝ)).add hi).pow 2
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hk₀ : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk₀]

theorem ae_gaussianCenteredZeroCount_strong_law :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, Tendsto
      (fun L : ℝ => gaussianCenteredZeroCount L ω/L) atTop (𝓝 (1/Real.pi)) := by
  let k (L : ℝ) := ⌊Real.sqrt L⌋₊
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop
  have ht := tendsto_square_succ_ratio
  have hu : Tendsto (fun k : ℕ => (k:ℝ)^2/((k:ℝ)+1)^2) atTop (𝓝 1) := by
    simpa only [inv_one,inv_div] using ht.inv₀ one_ne_zero
  filter_upwards [ae_gaussianCenteredZeroCount_strong_law_squares] with ω hω
  let f (k : ℕ) := gaussianCenteredZeroCount ((k:ℝ)^2) ω/(k:ℝ)^2
  have hf' : Tendsto (fun k : ℕ => f (k+1)) atTop (𝓝 (1/Real.pi)) :=
    hω.comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun j : ℕ => f j*((j:ℝ)^2/((j:ℝ)+1)^2)) atTop (𝓝 (1/Real.pi)) := by
    simpa only [mul_one] using hω.mul hu
  have hh : Tendsto (fun j : ℕ => f (j+1)*(((j:ℝ)+1)^2/(j:ℝ)^2)) atTop (𝓝 (1/Real.pi)) := by
    simpa only [mul_one] using hf'.mul ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp hk) (hh.comp hk)
  · filter_upwards [eventually_ge_atTop (1:ℝ),hk.eventually (eventually_ge_atTop (1:ℕ))] with L hL hK
    have hs : (k L:ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg L)
    have ht' : Real.sqrt L < (k L:ℝ)+1 := Nat.lt_floor_add_one _
    have hB : (k L:ℝ)^2 ≤ L := by
      simpa only [Real.sq_sqrt (zero_le_one.trans hL)] using
        pow_le_pow_left₀ (Nat.cast_nonneg (k L)) hs 2
    have hE : L ≤ ((k L:ℝ)+1)^2 := by
      simpa only [Real.sq_sqrt (zero_le_one.trans hL)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg L) ht'.le 2
    have hp : (0:ℝ) < (k L:ℝ) := Nat.cast_pos.mpr (by omega)
    have hnorm : f (k L)*((k L:ℝ)^2/((k L:ℝ)+1)^2) =
        gaussianCenteredZeroCount ((k L:ℝ)^2) ω/((k L:ℝ)+1)^2 := by
      unfold f
      field_simp [hp.ne']
    change f (k L)*((k L:ℝ)^2/((k L:ℝ)+1)^2) ≤ _
    rw [hnorm]
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (zero_lt_one.trans_le hL) hE).trans
      (div_le_div_of_nonneg_right (gaussianCenteredZeroCount_mono hB ω) (zero_le_one.trans hL))
  · filter_upwards [eventually_ge_atTop (1:ℝ),hk.eventually (eventually_ge_atTop (1:ℕ))] with L hL hK
    have hs : (k L:ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg L)
    have ht' : Real.sqrt L < (k L:ℝ)+1 := Nat.lt_floor_add_one _
    have hB : (k L:ℝ)^2 ≤ L := by
      simpa only [Real.sq_sqrt (zero_le_one.trans hL)] using
        pow_le_pow_left₀ (Nat.cast_nonneg (k L)) hs 2
    have hE : L ≤ ((k L:ℝ)+1)^2 := by
      simpa only [Real.sq_sqrt (zero_le_one.trans hL)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg L) ht'.le 2
    have hp : (0:ℝ) < (k L:ℝ) := Nat.cast_pos.mpr (by omega)
    have hnorm : f (k L+1)*(((k L:ℝ)+1)^2/(k L:ℝ)^2) =
        gaussianCenteredZeroCount (((k L:ℝ)+1)^2) ω/(k L:ℝ)^2 := by
      unfold f
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
    change _ ≤ f (k L+1)*(((k L:ℝ)+1)^2/(k L:ℝ)^2)
    rw [hnorm]
    exact (div_le_div_of_nonneg_right (gaussianCenteredZeroCount_mono hE ω) (zero_le_one.trans hL)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hp 2) hB)

end KacLimitSet2611
