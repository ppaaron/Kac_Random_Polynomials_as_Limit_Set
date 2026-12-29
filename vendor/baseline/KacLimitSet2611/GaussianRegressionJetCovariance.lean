import KacLimitSet2611.SechRegressionDerivL2
import KacLimitSet2611.SechCovarianceDeterminant
import KacLimitSet2611.GaussianIncrementJet

/-! The actual Gaussian jet covariance is a unit-determinant shear of
the observation covariance and the scaled residual covariance. -/

open MeasureTheory Matrix Set
open scoped RealInnerProductSpace BigOperators

namespace KacLimitSet2611

noncomputable def gaussianRegressionDerivativeScale {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  sechRegressionFactor ((List.ofFn u).erase (u i)) (u i)

theorem gaussianRegressionDerivativeScale_ne_zero {n : ℕ} {u : Fin n → ℝ}
    (hu : Function.Injective u) (i : Fin n) :
    gaussianRegressionDerivativeScale u i ≠ 0 := by
  apply sechRegressionFactor_ne_zero
  intro h
  exact ((List.nodup_ofFn.mpr hu).mem_erase_iff.mp h).1 rfl

theorem abs_gaussianRegressionDerivativeScale_eq_product {n : ℕ} {u : Fin n → ℝ}
    (hu : Function.Injective u) (i : Fin n) :
    |gaussianRegressionDerivativeScale u i| =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), |Real.tanh (u i - u j)| := by
  classical
  have habs (s : List ℝ) : |sechRegressionFactor s (u i)| =
      (s.map (fun v => |Real.tanh (u i - v)|)).prod := by
    induction s with
    | nil => simp [sechRegressionFactor]
    | cons a s ih => simp only [sechRegressionFactor_cons, abs_mul, ih, List.map_cons, List.prod_cons]
  have hs := List.nodup_ofFn.mpr hu
  have hset : ((List.ofFn u).erase (u i)).toFinset =
      (Finset.univ.filter (fun j : Fin n => j ≠ i)).image u := by
    ext v
    simp only [List.mem_toFinset, hs.mem_erase_iff, List.mem_ofFn, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, j, rfl⟩
      exact ⟨j, fun h => hne (congrArg u h), rfl⟩
    · rintro ⟨j, hne, rfl⟩
      exact ⟨fun h => hne (hu h), j, rfl⟩
  rw [gaussianRegressionDerivativeScale, habs, ← List.prod_toFinset _ (hs.erase _), hset,
    Finset.prod_image hu.injOn]

theorem prod_abs_gaussianRegressionDerivativeScale_eq_det {n : ℕ} {u : Fin n → ℝ}
    (hu : Function.Injective u) :
    (∏ i, |gaussianRegressionDerivativeScale u i|) = (sechCovarianceMatrix u).det := by
  simp_rw [abs_gaussianRegressionDerivativeScale_eq_product hu]
  exact (sechCovarianceMatrix_det_eq_abs_scale_product u).symm

noncomputable def gaussianRegressionDerivativeCovariance {n : ℕ} (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal (gaussianRegressionDerivativeScale u) * sechCovarianceMatrix u *
    diagonal (gaussianRegressionDerivativeScale u)

theorem gaussianRegressionDerivativeCovariance_apply {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) :
    gaussianRegressionDerivativeCovariance u i j =
      gaussianRegressionDerivativeScale u i * gaussianRegressionDerivativeScale u j *
        sechCovariance (u i) (u j) := by
  rw [gaussianRegressionDerivativeCovariance, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (_ * sechCovariance (u i) (u j)) * _ = _
  ring

theorem sechCovarianceMatrix_posDef {n : ℕ} {u : Fin n → ℝ} (hu : Function.Injective u) :
    (sechCovarianceMatrix u).PosDef := by
  have he : (gaussianPathJetCovariance u).submatrix Sum.inl Sum.inl = sechCovarianceMatrix u := by
    ext i j
    exact gaussianSechL2_inner (u i) (u j)
  rw [← he]
  exact (gaussianPathJetCovariance_posDef u hu).submatrix Sum.inl_injective

theorem gaussianRegressionDerivativeCovariance_posDef {n : ℕ} {u : Fin n → ℝ}
    (hu : Function.Injective u) : (gaussianRegressionDerivativeCovariance u).PosDef := by
  let S := diagonal (gaussianRegressionDerivativeScale u)
  have hS : Function.Injective S.mulVec := by
    intro x y he
    funext i
    apply mul_left_cancel₀ (gaussianRegressionDerivativeScale_ne_zero hu i)
    simpa only [S, Matrix.mulVec_diagonal] using congrFun he i
  have ht : Sᴴ = S := by
    simp [S]
  simpa only [ht] using (sechCovarianceMatrix_posDef hu).conjTranspose_mul_mul_same hS

private theorem gram_sum_smul {I J E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix J I ℝ) (f : I → E) :
    gram ℝ (fun j => ∑ i, M j i • f i) = M * gram ℝ f * Mᵀ := by
  ext i j
  simp only [gram, of_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem gaussianPathJetCovariance_eq_regression_shear {n : ℕ} (u : Fin n → ℝ)
    (hu : Function.Injective u) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      gaussianPathJetCovariance u = fromBlocks 1 0 B 1 *
        fromBlocks (sechCovarianceMatrix u) 0 0 (gaussianRegressionDerivativeCovariance u) *
        (fromBlocks 1 0 B 1)ᵀ := by
  classical
  let s := List.ofFn u
  let V (i : Fin n) := gaussianSechL2 (u i)
  let R (i : Fin n) := gaussianRegressionDerivL2 s (u i)
  let F : Fin n ⊕ Fin n → Lp ℝ 2 gaussianCoefficientMeasure := Sum.elim V R
  have hs : s.Nodup := List.nodup_ofFn.mpr hu
  have hmem (i : Fin n) : u i ∈ s := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hrow (i : Fin n) : ∃ b : Fin n → ℝ, (∑ j, b j • V j) = gaussianSechDerivL2 (u i) - R i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    apply gaussianSechDerivL2_sub_regressionDeriv_mem_submodule
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact Submodule.subset_span ⟨j,rfl⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i => (hrow i).choose)
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 1 0 B 1
  have hlin (i : Fin n) : (∑ j, B i j • V j) + R i = gaussianSechDerivL2 (u i) := by
    change (∑ j, (hrow i).choose j • V j) + R i = _
    rw [(hrow i).choose_spec, sub_add_cancel]
  have hvec : (fun i => gaussianJetL2 (Sum.map u u i)) = fun i => ∑ j, M i j • F j := by
    funext i
    cases i with
    | inl i => simp [M, F, V, gaussianJetL2, Fintype.sum_sum_type, Matrix.one_apply, ite_smul]
    | inr i =>
      simpa [M, F, gaussianJetL2, Fintype.sum_sum_type, Matrix.one_apply, ite_smul] using (hlin i).symm
  have hgram : gram ℝ F =
      fromBlocks (sechCovarianceMatrix u) 0 0 (gaussianRegressionDerivativeCovariance u) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact gaussianSechL2_inner (u i) (u j)
    · change ⟪V i, R j⟫ = 0
      rw [real_inner_comm]
      exact gaussianRegressionDerivL2_inner_observation s hs (u j) (u i) (hmem i)
    · exact gaussianRegressionDerivL2_inner_observation s hs (u i) (u j) (hmem j)
    · change ⟪R i, R j⟫ = gaussianRegressionDerivativeCovariance u i j
      rw [gaussianRegressionDerivativeCovariance_apply]
      exact gaussianRegressionDerivL2_inner_at_sites s hs (u i) (u j) (hmem i) (hmem j)
  refine ⟨B, ?_⟩
  change gaussianPathJetCovariance u = M * _ * Mᵀ
  rw [gaussianPathJetCovariance, hvec, gram_sum_smul, hgram]

end KacLimitSet2611
