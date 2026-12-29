import KacLimitSet2611.GaussianGridWienerHopfApproximation
import KacLimitSet2611.GaussianGridRectangleIntegral
import KacLimitSet2611.DeterminantEntryStability
import KacLimitSet2611.HadamardSeriesBound
import KacLimitSet2611.WienerHopfFredholmCoefficient

/-! Scalar grid coefficients converge to the integrated Fredholm coefficients. -/

open MeasureTheory Matrix Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def gaussianGridFredholmCoeff (L : ℝ) (m k : ℕ) : ℝ :=
  (∑ p : Fin k → Fin (m+1),
    ((gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).submatrix p p).det)/(k.factorial : ℝ)

private theorem gaussianGridFredholmCoeff_eq_weighted {L : ℝ} (hL : 0 < L) (m k : ℕ) :
    gaussianGridFredholmCoeff L m k =
      (∑ p : Fin k → Fin (m+1), (gaussianGridStep 0 L m)^k *
        ((gaussianNormalizedGridWienerHopfMatrix L m).submatrix p p).det)/(k.factorial : ℝ) := by
  let δ := gaussianGridStep 0 L m
  have hp : 0 < δ := gaussianGridStep_pos hL m
  have hq : gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) =
      δ • gaussianNormalizedGridWienerHopfMatrix L m := by
    simp only [gaussianNormalizedGridWienerHopfMatrix, show gaussianGridStep 0 L m = δ from rfl,
      smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  unfold gaussianGridFredholmCoeff
  rw [hq]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  change (δ • (gaussianNormalizedGridWienerHopfMatrix L m).submatrix p p).det = _
  rw [Matrix.det_smul, Fintype.card_fin]

private theorem gaussianGrid_weighted_sum_constant (L : ℝ) (m k : ℕ) (C : ℝ) :
    (∑ _ : Fin k → Fin (m+1), (gaussianGridStep 0 L m)^k*C) = L^k*C := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← mul_assoc, ← mul_pow]
  rw [mul_comm ((m:ℝ)+1), gaussianGridStep_mul_cells]

theorem gaussianGridFredholmCoeff_abs_le {L : ℝ} (hL : 0 < L) (m k : ℕ) :
    |gaussianGridFredholmCoeff L m k| ≤ (Real.sqrt k*(L/Real.pi))^k/(k.factorial:ℝ) := by
  let δ := gaussianGridStep 0 L m
  have hp : 0 < δ := gaussianGridStep_pos hL m
  rw [gaussianGridFredholmCoeff_eq_weighted hL, abs_div, abs_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin k → Fin (m+1), δ^k*(Real.sqrt k*(1/Real.pi))^k := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
      exact abs_det_le_hadamard_entry_bound k _ (by positivity)
        (fun i j => gaussianNormalizedGridWienerHopfMatrix_abs_le hL m (p i) (p j))
    _ = _ := by
      rw [gaussianGrid_weighted_sum_constant, ← mul_pow]
      congr 1
      ring

private theorem whCubeMeasure_eq_halfOpen_restrict (L : ℝ) (k : ℕ) :
    whCubeMeasure L k =
      volume.restrict (halfOpenRectangle (fun _ : Fin k => (0:ℝ)) (fun _ => L)) := by
  simp only [whCubeMeasure, whWindowMeasure, ← restrict_Ico_eq_restrict_Icc]
  exact (Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure ℝ))
    (fun _ => Ico 0 L)).symm

theorem tendsto_gaussianGridFredholmCoeff {L : ℝ} (hL : 0 < L) (k : ℕ) :
    Tendsto (fun m => gaussianGridFredholmCoeff L m k) atTop (𝓝 (whFredholmCoeff L k)) := by
  let δ := gaussianGridStep 0 L
  let C := 1+1/Real.pi
  let A (m : ℕ) (p : Fin k → Fin (m+1)) := (gaussianNormalizedGridWienerHopfMatrix L m).submatrix p p
  let Y (m : ℕ) (p : Fin k → Fin (m+1)) := gaussianGridTag (fun _ : Fin k => (0:ℝ)) (fun _ => L) m p
  let X (m : ℕ) := ∑ p : Fin k → Fin (m+1), (δ m)^k*(A m p).det
  let Z (m : ℕ) := ∑ p : Fin k → Fin (m+1), (δ m)^k*whKernelMinor k (Y m p)
  have hC : 1 ≤ C := by dsimp only [C]; linarith [show 0 ≤ 1/Real.pi by positivity]
  have hc : 1/Real.pi ≤ C := by dsimp only [C]; linarith
  have hd (m : ℕ) (p : Fin k → Fin (m+1)) :
      |(A m p).det-whKernelMinor k (Y m p)| ≤
        (k.factorial:ℝ)*(k:ℝ)*((1/Real.pi)*δ m)*C^k := by
    apply abs_det_sub_det_le_of_entry_bounds _ _ hC
    · intro i j
      exact (gaussianNormalizedGridWienerHopfMatrix_abs_le hL m (p i) (p j)).trans hc
    · intro i j
      rw [whKernelMatrix, abs_of_pos (whDensity_pos _)]
      exact (whDensity_le _).trans hc
    · intro i j
      exact gaussianNormalizedGridWienerHopfMatrix_approx hL m (p i) (p j)
  have he (m : ℕ) :
      |X m-Z m| ≤ L^k*((k.factorial:ℝ)*(k:ℝ)*((1/Real.pi)*δ m)*C^k) := by
    dsimp only [X,Z]
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hp := (gaussianGridStep_pos hL m).le
    calc
      _ ≤ ∑ _ : Fin k → Fin (m+1), (δ m)^k*((k.factorial:ℝ)*(k:ℝ)*((1/Real.pi)*δ m)*C^k) := by
        apply Finset.sum_le_sum
        intro p _
        rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hp k)]
        exact mul_le_mul_of_nonneg_left (hd m p) (pow_nonneg hp k)
      _ = _ := gaussianGrid_weighted_sum_constant L m k _
  have hzero : Tendsto (fun m => X m-Z m) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) he ?_
    have h := (tendsto_gaussianGridStep 0 L).const_mul (1/Real.pi)
    have hh := ((h.const_mul ((k.factorial:ℝ)*(k:ℝ))).mul_const (C^k)).const_mul (L^k)
    simpa only [δ, mul_zero, zero_mul] using hh
  have hz : Tendsto Z atTop (𝓝 (∫ x, whKernelMinor k x ∂whCubeMeasure L k)) := by
    rw [whCubeMeasure_eq_halfOpen_restrict]
    have h := tendsto_gaussianGrid_riemann_sum_setIntegral (fun _ : Fin k => hL)
      (continuous_whKernelMinor k).continuousOn
    simpa only [Z, Y, δ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hx : Tendsto X atTop (𝓝 (∫ x, whKernelMinor k x ∂whCubeMeasure L k)) := by
    have h := hzero.add hz
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall (fun m => sub_add_cancel (X m) (Z m)))
  have hh := hx.div_const (k.factorial:ℝ)
  exact hh.congr' (Eventually.of_forall (fun m => (gaussianGridFredholmCoeff_eq_weighted hL m k).symm))

end KacLimitSet2611
