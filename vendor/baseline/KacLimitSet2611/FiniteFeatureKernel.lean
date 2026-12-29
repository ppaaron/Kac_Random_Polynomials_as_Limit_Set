import KacLimitSet2611.BoundedKernelIterate

/-! Exact power integrals for a finite feature kernel. The pairwise integrability
hypothesis permits finite Fubini without any determinant or trace-limit premise. -/

open MeasureTheory Finset Matrix

namespace KacLimitSet2611

noncomputable def featureKernel {ι : Type*} [Fintype ι] (F g : ι → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, F i x*g i y

noncomputable def featurePairMatrix {ι : Type*} (μ : Measure ℝ) (F g : ι → ℝ → ℝ) :
    Matrix ι ι ℝ := fun i j => ∫ t, g i t*F j t ∂μ

noncomputable def featureMatrixKernel {ι : Type*} [Fintype ι] (F g : ι → ℝ → ℝ)
    (P : Matrix ι ι ℝ) (x y : ℝ) : ℝ := ∑ i, ∑ j, F i x*P i j*g j y

theorem featureMatrixKernel_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F g : ι → ℝ → ℝ) (x y : ℝ) : featureMatrixKernel F g 1 x y = featureKernel F g x y := by
  simp [featureMatrixKernel, featureKernel, Matrix.one_apply, mul_ite, ite_mul]

theorem integral_triple_fintype_sum {ι κ χ : Type*} [Fintype ι] [Fintype κ] [Fintype χ]
    (μ : Measure ℝ) (f : ι → κ → χ → ℝ → ℝ) (hf : ∀ i j k, Integrable (f i j k) μ) :
    (∫ t, ∑ i, ∑ j, ∑ k, f i j k t ∂μ) = ∑ i, ∑ j, ∑ k, ∫ t, f i j k t ∂μ := by
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro i _
    rw [integral_finset_sum]
    · apply sum_congr rfl
      intro j _
      exact integral_finset_sum _ (fun k _ => hf i j k)
    · intro j _
      exact integrable_finset_sum _ (fun k _ => hf i j k)
  · intro i _
    exact integrable_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hf i j k))

theorem integral_featureKernel_mul_matrixKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) (F g : ι → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun t => g i t*F j t) μ) (P : Matrix ι ι ℝ) (x y : ℝ) :
    (∫ t, featureKernel F g x t*featureMatrixKernel F g P t y ∂μ) =
      featureMatrixKernel F g (featurePairMatrix μ F g * P) x y := by
  have he : (fun t => featureKernel F g x t*featureMatrixKernel F g P t y) =
      fun t => ∑ i, ∑ j, ∑ k, (F i x*P j k*g k y)*(g i t*F j t) := by
    funext t
    unfold featureKernel featureMatrixKernel
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [he, integral_triple_fintype_sum μ _ (fun i j k => (h i j).const_mul _)]
  simp_rw [integral_const_mul]
  unfold featureMatrixKernel
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [Matrix.mul_apply, mul_sum, sum_mul, featurePairMatrix]
  apply sum_congr rfl
  intro j _
  ring

theorem kernelIterate_featureKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) (F g : ι → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun t => g i t*F j t) μ) (n : ℕ) (x y : ℝ) :
    kernelIterate μ (featureKernel F g) n x y =
      featureMatrixKernel F g ((featurePairMatrix μ F g)^n) x y := by
  induction n generalizing x y with
  | zero => rw [kernelIterate_zero, pow_zero, featureMatrixKernel_one]
  | succ n ih =>
      simp_rw [kernelIterate_succ, ih]
      rw [integral_featureKernel_mul_matrixKernel μ F g h, pow_succ']

theorem integrable_featureMatrixKernel_diagonal {ι : Type*} [Fintype ι]
    (μ : Measure ℝ) (F g : ι → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun t => g i t*F j t) μ) (P : Matrix ι ι ℝ) :
    Integrable (fun x => featureMatrixKernel F g P x x) μ := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  convert (h j i).const_mul (P i j) using 1
  funext t
  ring

theorem integral_featureMatrixKernel_diagonal {ι : Type*} [Fintype ι]
    (μ : Measure ℝ) (F g : ι → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun t => g i t*F j t) μ) (P : Matrix ι ι ℝ) :
    (∫ x, featureMatrixKernel F g P x x ∂μ) = (P*featurePairMatrix μ F g).trace := by
  have hij (i j : ι) : Integrable (fun t => F i t*P i j*g j t) μ := by
    convert (h j i).const_mul (P i j) using 1
    funext t
    ring
  unfold featureMatrixKernel
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hij i j))]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hij i j)]
  apply sum_congr rfl
  intro j _
  change (∫ t, F i t*P i j*g j t ∂μ) = P i j*(∫ t, g j t*F i t ∂μ)
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by ring)

theorem integral_kernelIterate_feature_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) (F g : ι → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun t => g i t*F j t) μ) (n : ℕ) :
    (∫ x, kernelIterate μ (featureKernel F g) n x x ∂μ) =
      ((featurePairMatrix μ F g)^(n+1)).trace := by
  simp_rw [kernelIterate_featureKernel μ F g h]
  rw [integral_featureMatrixKernel_diagonal μ F g h, pow_succ]

end KacLimitSet2611
