import KacLimitSet2611.WeightedSignPfaffian

/-! The squared joint generating function of the strict sign changes
has a determinant for arbitrary nonnegative weights on the cells. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def gaussianWeightedSignValue (l r θ : ι → ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i, if gaussianRegularProcess (l i) ω*gaussianRegularProcess (r i) ω < 0 then θ i else 0

noncomputable def gaussianWeightedGeneratingMatrix (l r θ : ι → ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ := by
  let d (i : ι) := Real.sqrt ((Real.exp (θ i)-1)/2)
  exact -(pairScaledMatrix d (gaussianPairSignMatrix l r)) +
    ∑ i, (1+(d i)^2) • pairedSkewEdge i

theorem gaussianWeightedGeneratingMatrix_skew (l r θ : ι → ℝ) :
    (gaussianWeightedGeneratingMatrix l r θ).transpose = -(gaussianWeightedGeneratingMatrix l r θ) := by
  simp only [gaussianWeightedGeneratingMatrix,transpose_add,transpose_neg,transpose_sum,
    transpose_smul,pairedSkewEdge_skew,smul_neg,Finset.sum_neg_distrib,neg_add,
    pairScaledMatrix_skew _ _ (gaussianPairSignMatrix_skew l r)]

theorem gaussianWeightedSign_mgf_eq_pairedPfaffian (l r θ : ι → ℝ)
    (h : ∀ i, l i ≤ r i) (hs : ∀ i j, i < j → r i ≤ l j)
    (hθ : ∀ i, 0 ≤ θ i) :
    mgf (gaussianWeightedSignValue l r θ) gaussianCoefficientMeasure 1 =
      pairedMatrixPfaffianOn Finset.univ (gaussianWeightedGeneratingMatrix l r θ) := by
  let d (i : ι) := Real.sqrt ((Real.exp (θ i)-1)/2)
  have hd (i : ι) : (d i)^2 = (Real.exp (θ i)-1)/2 :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (hθ i))) (by norm_num))
  have hne : ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ i,
      gaussianRegularProcess (l i) ω ≠ 0 ∧ gaussianRegularProcess (r i) ω ≠ 0 :=
    ae_all_iff.mpr (fun i => (gaussianRegularProcess_ne_zero_ae (l i)).and
      (gaussianRegularProcess_ne_zero_ae (r i)))
  rw [gaussianWeightedGeneratingMatrix,gaussianPairedPfaffian_eq_integral_weighted_signProduct _ l r h hs]
  unfold mgf
  apply integral_congr_ae
  filter_upwards [hne] with ω hω
  simp only [one_mul,gaussianWeightedSignValue,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  let x := gaussianRegularProcess (l i) ω
  let y := gaussianRegularProcess (r i) ω
  have hsign := indicator_strictSignChange_eq_sign_product (hω i).1 (hω i).2
  change (if x*y < 0 then (1:ℝ) else 0) = (1-Real.sign x*Real.sign y)/2 at hsign
  change Real.exp (if x*y < 0 then θ i else 0) =
    1+(d i)^2-(d i)^2*(Real.sign x*Real.sign y)
  rw [hd]
  by_cases hxy : x*y < 0
  · rw [if_pos hxy] at hsign ⊢
    have he : Real.sign x*Real.sign y = -1 := by linarith
    rw [he]
    ring
  · rw [if_neg hxy] at hsign ⊢
    have he : Real.sign x*Real.sign y = 1 := by linarith
    rw [he,Real.exp_zero]
    ring

theorem gaussianWeightedSign_mgf_sq_eq_det (l r θ : ι → ℝ)
    (h : ∀ i, l i ≤ r i) (hs : ∀ i j, i < j → r i ≤ l j)
    (hθ : ∀ i, 0 ≤ θ i) :
    (mgf (gaussianWeightedSignValue l r θ) gaussianCoefficientMeasure 1)^2 =
      (gaussianWeightedGeneratingMatrix l r θ).det := by
  let S : Finset ι := Finset.univ
  let j : S ≃ ι :=
    ⟨Subtype.val,fun i => ⟨i,Finset.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  let e := (pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv).trans
    (j.prodCongr (Equiv.refl (Fin 2)))
  let A := gaussianWeightedGeneratingMatrix l r θ
  rw [gaussianWeightedSign_mgf_eq_pairedPfaffian l r θ h hs hθ]
  change (matrixPfaffian (A.submatrix e e))^2 = A.det
  rw [matrixPfaffian_sq_eq_det _ _ (matrix_submatrix_skew (gaussianWeightedGeneratingMatrix_skew l r θ) e),
    Matrix.det_submatrix_equiv_self]

end KacLimitSet2611
