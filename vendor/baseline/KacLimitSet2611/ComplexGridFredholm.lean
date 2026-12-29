import KacLimitSet2611.GaussianGridFredholmLimit

/-! Complex scalar parameters for the grid Fredholm determinant. -/

open MeasureTheory Matrix Filter
open scoped BigOperators Topology ENNReal Polynomial

namespace KacLimitSet2611

noncomputable def complexWhFredholmKernelSeries (L : ℝ) (q : ℂ) : ℂ :=
  ∑' k, (whFredholmCoeff L k : ℂ)*q^k

theorem complexWhFredholmKernelSeries_ofReal (L : ℝ) (q : ℝ) :
    complexWhFredholmKernelSeries L q = (whFredholmKernelSeries L q : ℂ) := by
  rw [complexWhFredholmKernelSeries, whFredholmKernelSeries, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]

theorem complexWhFredholmKernelSeries_entire {L : ℝ} (hL : 0 ≤ L) :
    AnalyticOnNhd ℂ (complexWhFredholmKernelSeries L) Set.univ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (whFredholmCoeff L k : ℂ))
  have hp : complexWhFredholmKernelSeries L = p.sum := by
    funext q
    simpa only [p, complexWhFredholmKernelSeries, smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq (fun k => (whFredholmCoeff L k : ℂ)) q).symm
  have hrad (r : NNReal) : (r:ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    have h := summable_abs_whFredholmTerms L (r:ℝ) hL
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (pow_nonneg r.coe_nonneg _), mul_comm] using h
  rw [hp]
  intro q _
  let r : NNReal := ‖q‖₊+1
  have hr : (0:ENNReal) < r := by positivity
  apply (p.hasFPowerSeriesOnBall (hr.trans_le (hrad r))).analyticAt_of_mem
  apply lt_of_lt_of_le _ (hrad r)
  change edist q 0 < (r:ENNReal)
  rw [edist_dist, dist_zero_right]
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    (show ‖q‖ < (r : ℝ) by dsimp [r]; norm_num)

noncomputable def complexGridScalarDet (L : ℝ) (m : ℕ) (q : ℂ) : ℂ :=
  (1+q • (gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).map Complex.ofReal).det

private theorem map_polynomial_grid_matrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) ℝ) (φ : ℝ[X] →+* R) :
    (1+(Polynomial.X : ℝ[X]) • A.map Polynomial.C).map φ =
      1+φ Polynomial.X • A.map (fun x => φ (Polynomial.C x)) := by
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  exact mul_comm _ _

theorem complexGridScalarDet_eq_series (L : ℝ) (m : ℕ) (q : ℂ) :
    complexGridScalarDet L m q = ∑' k, (gaussianGridFredholmCoeff L m k : ℂ)*q^k := by
  let A := gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)
  let s := Finset.range (m+2)
  have hP : (1+(Polynomial.X : ℝ[X]) • A.map Polynomial.C).det =
      ∑ k ∈ s, Polynomial.C (gaussianGridFredholmCoeff L m k)*Polynomial.X^k := by
    apply Polynomial.funext
    intro x
    change (Polynomial.evalRingHom x) _ = (Polynomial.evalRingHom x) _
    rw [RingHom.map_det]
    change ((1+(Polynomial.X : ℝ[X]) • A.map Polynomial.C).map (Polynomial.evalRingHom x)).det = _
    rw [map_polynomial_grid_matrix]
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [show A.map (fun y : ℝ => y) = A from Matrix.map_id A]
    exact (det_one_add_smul_ordered_expansion (m+1) A x).trans
      (Finset.sum_congr rfl (fun k _ => mul_comm _ _))
  have h := congrArg (Polynomial.aeval q : ℝ[X] →ₐ[ℝ] ℂ) hP
  change (Polynomial.aeval q : ℝ[X] →ₐ[ℝ] ℂ) _ = _ at h
  rw [AlgHom.map_det] at h
  change ((1+(Polynomial.X : ℝ[X]) • A.map Polynomial.C).map
    (Polynomial.aeval q : ℝ[X] →ₐ[ℝ] ℂ).toRingHom).det = _ at h
  rw [map_polynomial_grid_matrix] at h
  have hb : complexGridScalarDet L m q = ∑ k ∈ s, (gaussianGridFredholmCoeff L m k : ℂ)*q^k := by
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum, map_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C] at h
    exact h
  rw [hb]
  symm
  apply tsum_eq_sum
  intro k hk
  have hlarge : m+1 < k := by
    simp only [s, Finset.mem_range] at hk
    omega
  simp only [gaussianGridFredholmCoeff_eq_zero_of_large L hlarge, Complex.ofReal_zero, zero_mul]

theorem tendsto_complexGridScalarDet {L : ℝ} (hL : 0 < L) (q : ℂ) :
    Tendsto (fun m => complexGridScalarDet L m q) atTop (𝓝 (complexWhFredholmKernelSeries L q)) := by
  simp_rw [complexGridScalarDet_eq_series, complexWhFredholmKernelSeries]
  let C := ‖q‖*(L/Real.pi)
  apply tendsto_tsum_of_dominated_convergence (summable_hadamard_entry_bound C (by
    dsimp only [C]
    positivity))
  · intro k
    exact (((Complex.continuous_ofReal.tendsto _).comp (tendsto_gaussianGridFredholmCoeff hL k)).mul_const _)
  · apply Eventually.of_forall
    intro m k
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    calc
      _ ≤ ((Real.sqrt k*(L/Real.pi))^k/(k.factorial:ℝ))*‖q‖^k :=
        mul_le_mul_of_nonneg_right (gaussianGridFredholmCoeff_abs_le hL m k) (pow_nonneg (norm_nonneg _) _)
      _ = _ := by
        rw [div_mul_eq_mul_div, ← mul_pow]
        congr 2
        dsimp only [C]
        ring

end KacLimitSet2611
