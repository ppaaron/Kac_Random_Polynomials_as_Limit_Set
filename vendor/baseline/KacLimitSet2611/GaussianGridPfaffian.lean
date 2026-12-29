import KacLimitSet2611.GaussianPairedSignMoments
import KacLimitSet2611.GaussianGridGeneratingFunction
import KacLimitSet2611.MatrixPfaffianCayley

/-! An exact finite-grid pgf and its square as a determinant. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace KacLimitSet2611

private theorem pairedMatrixPfaffianOn_smul {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A) (p : ℝ) :
    pairedMatrixPfaffianOn S (p • A) = p^S.card * pairedMatrixPfaffianOn S A := by
  let e := pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv
  let q (i : Fin (2*S.card)) : ι × Fin 2 := ((e i).1.val,(e i).2)
  change matrixPfaffian (p • A.submatrix q q) = p^S.card * matrixPfaffian (A.submatrix q q)
  exact matrixPfaffian_smul _ (matrix_submatrix_skew hA _) p

theorem gaussianPairedPfaffian_eq_integral_affine_signProduct {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (l r : ι → ℝ) (h : ∀ i, l i ≤ r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (c : ι → ℝ) (p : ℝ) :
    pairedMatrixPfaffianOn S (p • gaussianPairSignMatrix l r+∑ i ∈ S,c i • pairedSkewEdge i) =
      ∫ ω, ∏ i ∈ S, (c i+p*(Real.sign (gaussianRegularProcess (l i) ω) *
        Real.sign (gaussianRegularProcess (r i) ω))) ∂gaussianCoefficientMeasure := by
  let A := gaussianPairSignMatrix l r
  let P (i : ι) (ω : ℕ → ℝ) :=
    Real.sign (gaussianRegularProcess (l i) ω) * Real.sign (gaussianRegularProcess (r i) ω)
  have hs : A.transpose = -A := gaussianPairSignMatrix_skew l r
  have hs' : (p • A).transpose = -(p • A) := by rw [transpose_smul, hs, smul_neg]
  have hi (i : ι) : Measurable (P i) :=
    (measurable_realSign.comp (measurable_gaussianRegularProcess (l i))).mul
      (measurable_realSign.comp (measurable_gaussianRegularProcess (r i)))
  have hP (U : Finset ι) : Integrable (fun ω => ∏ i ∈ U,P i ω) gaussianCoefficientMeasure := by
    apply (integrable_const (1:ℝ)).mono'
      (Finset.measurable_prod _ (fun i _ => hi i)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro i _
    dsimp only [P]
    rw [abs_mul]
    exact mul_le_one₀ (abs_realSign_le_one _) (abs_nonneg _) (abs_realSign_le_one _)
  have hp (U : Finset ι) :
      pairedMatrixPfaffianOn U (p • A) = ∫ ω, ∏ i ∈ U,p * P i ω ∂gaussianCoefficientMeasure := by
    rw [pairedMatrixPfaffianOn_smul U A hs p, show A = gaussianPairSignMatrix l r from rfl,
      pairedMatrixPfaffianOn_gaussianPairSign U l r h hsep]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, integral_const_mul, P]
  change pairedMatrixPfaffianOn S (p • A+∑ i ∈ S,c i • pairedSkewEdge i) =
    ∫ ω, ∏ i ∈ S,(c i+p*P i ω) ∂gaussianCoefficientMeasure
  rw [pairedMatrixPfaffianOn_pair_expansion S S Finset.Subset.rfl _ hs']
  simp_rw [hp, Finset.prod_add]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro U _
    exact (integral_const_mul _ _).symm
  · intro U _
    simp only [Finset.prod_mul_distrib, Finset.prod_const]
    exact ((hP (S \ U)).const_mul (p^(S \ U).card)).const_mul _

noncomputable def gaussianGridGeneratingMatrix (a b : ℝ) (m : ℕ) (θ : ℝ) :
    Matrix (Fin (m+1) × Fin 2) (Fin (m+1) × Fin 2) ℝ :=
  let p := (1-Real.exp θ)/2
  p • gaussianPairSignMatrix (fun j => gaussianGridPoint a b m j.val)
    (fun j => gaussianGridPoint a b m (j.val+1)) +
    ∑ j : Fin (m+1), (1-p) • pairedSkewEdge j

theorem gaussianGridGeneratingMatrix_skew (a b : ℝ) (m : ℕ) (θ : ℝ) :
    (gaussianGridGeneratingMatrix a b m θ).transpose = -(gaussianGridGeneratingMatrix a b m θ) := by
  simp only [gaussianGridGeneratingMatrix, transpose_add, transpose_smul, gaussianPairSignMatrix_skew,
    transpose_sum, pairedSkewEdge_skew, smul_neg, Finset.sum_neg_distrib, neg_add]

theorem gaussianGrid_sign_count_mgf_eq_pairedPfaffian {a b : ℝ} (hab : a ≤ b) (m : ℕ) (θ : ℝ) :
    mgf (fun ω => (gaussianGridSignCount a b m ω : ℝ)) gaussianCoefficientMeasure θ =
      pairedMatrixPfaffianOn Finset.univ (gaussianGridGeneratingMatrix a b m θ) := by
  let l (j : Fin (m+1)) := gaussianGridPoint a b m j.val
  let r (j : Fin (m+1)) := gaussianGridPoint a b m (j.val+1)
  let p := (1-Real.exp θ)/2
  have h (j : Fin (m+1)) : l j ≤ r j := gaussianGridPoint_mono hab m (Nat.le_succ _)
  have hs (i j : Fin (m+1)) (hij : i < j) : r i ≤ l j :=
    gaussianGridPoint_mono hab m (Fin.lt_def.mp hij)
  unfold mgf gaussianGridGeneratingMatrix
  rw [gaussianPairedPfaffian_eq_integral_affine_signProduct _ l r h hs (fun _ => 1-p) p]
  apply integral_congr_ae
  filter_upwards [gaussianGrid_exp_eq_sign_product (a := a) (b := b) m θ] with ω hω
  let f (j : ℕ) := 1-p+p*(Real.sign (gaussianRegularProcess (gaussianGridPoint a b m j) ω) *
    Real.sign (gaussianRegularProcess (gaussianGridPoint a b m (j+1)) ω))
  change _ = ∏ j : Fin (m+1), f j.val
  rw [Fin.prod_univ_eq_prod_range]
  exact hω

theorem gaussianGrid_sign_count_mgf_sq_eq_det {a b : ℝ} (hab : a ≤ b) (m : ℕ) (θ : ℝ) :
    (mgf (fun ω => (gaussianGridSignCount a b m ω : ℝ)) gaussianCoefficientMeasure θ)^2 =
      (gaussianGridGeneratingMatrix a b m θ).det := by
  let S : Finset (Fin (m+1)) := Finset.univ
  let u : S ≃ Fin (m+1) :=
    ⟨Subtype.val, fun j => ⟨j,Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  let e := (pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv).trans (u.prodCongr (Equiv.refl (Fin 2)))
  let A := gaussianGridGeneratingMatrix a b m θ
  rw [gaussianGrid_sign_count_mgf_eq_pairedPfaffian hab]
  change (matrixPfaffian (A.submatrix e e))^2 = A.det
  rw [matrixPfaffian_sq_eq_det _ _ (matrix_submatrix_skew (gaussianGridGeneratingMatrix_skew a b m θ) e),
    Matrix.det_submatrix_equiv_self]

end KacLimitSet2611
