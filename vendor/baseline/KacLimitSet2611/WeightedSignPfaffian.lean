import KacLimitSet2611.GaussianGridPfaffian

/-! A separate generating weight can be assigned to every pair of
ordered Gaussian observations. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

noncomputable def pairScaledMatrix {ι : Type*} (d : ι → ℝ)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Matrix.of (fun i j => d i.1*A i j*d j.1)

theorem pairScaledMatrix_skew {ι : Type*} (d : ι → ℝ)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A) :
    (pairScaledMatrix d A).transpose = -(pairScaledMatrix d A) := by
  ext i j
  have hs : A j i = -A i j := congrFun (congrFun hA i) j
  simp only [pairScaledMatrix,transpose_apply,of_apply,neg_apply,hs]
  ring

theorem pairedMatrixPfaffianOn_pairScaledMatrix {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (d : ι → ℝ) (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A) :
    pairedMatrixPfaffianOn S (pairScaledMatrix d A) =
      (∏ i ∈ S,(d i)^2)*pairedMatrixPfaffianOn S A := by
  let e := pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv
  let q (i : Fin (2*S.card)) : ι × Fin 2 := ((e i).1.val,(e i).2)
  let D := diagonal (fun i : Fin (2*S.card) => d (q i).1)
  have he : (pairScaledMatrix d A).submatrix q q = D*(A.submatrix q q)*D.transpose := by
    rw [show D.transpose = D from diagonal_transpose _]
    ext i j
    simp [D,pairScaledMatrix,diagonal_mul,mul_diagonal]
  change matrixPfaffian ((pairScaledMatrix d A).submatrix q q) =
    (∏ i ∈ S,(d i)^2)*matrixPfaffian (A.submatrix q q)
  rw [he,matrixPfaffian_congruence _ _ (matrix_submatrix_skew hA q)]
  congr 1
  rw [show D.det = ∏ i : Fin (2*S.card), d (q i).1 from det_diagonal]
  have h := e.prod_comp (fun p : S × Fin 2 => d p.1.val)
  simp only [q] at *
  rw [h,Fintype.prod_prod_type]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact Finset.prod_coe_sort S (fun i => (d i)^2)

private theorem pairedMatrixPfaffianOn_neg_weighted {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A) :
    pairedMatrixPfaffianOn S (-A) = (-1:ℝ)^S.card * pairedMatrixPfaffianOn S A := by
  let e := pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv
  let q (i : Fin (2*S.card)) : ι × Fin 2 := ((e i).1.val,(e i).2)
  change matrixPfaffian (-(A.submatrix q q)) = _*matrixPfaffian (A.submatrix q q)
  simpa only [neg_one_smul] using matrixPfaffian_smul (A.submatrix q q)
    (matrix_submatrix_skew hA q) (-1)

theorem gaussianPairedPfaffian_eq_integral_weighted_signProduct {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (l r : ι → ℝ) (h : ∀ i, l i ≤ r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (c d : ι → ℝ) :
    pairedMatrixPfaffianOn S (-(pairScaledMatrix d (gaussianPairSignMatrix l r))+
      ∑ i ∈ S,c i • pairedSkewEdge i) =
      ∫ ω, ∏ i ∈ S, (c i-(d i)^2*(Real.sign (gaussianRegularProcess (l i) ω) *
        Real.sign (gaussianRegularProcess (r i) ω))) ∂gaussianCoefficientMeasure := by
  let A := gaussianPairSignMatrix l r
  let B := pairScaledMatrix d A
  let p (i : ι) := -(d i)^2
  let P (i : ι) (ω : ℕ → ℝ) :=
    Real.sign (gaussianRegularProcess (l i) ω)*Real.sign (gaussianRegularProcess (r i) ω)
  have hA : A.transpose = -A := gaussianPairSignMatrix_skew l r
  have hB : B.transpose = -B := pairScaledMatrix_skew d A hA
  have hBs : (-B).transpose = -(-B) := by rw [transpose_neg,hB]
  have hm (i : ι) : Measurable (P i) :=
    (measurable_realSign.comp (measurable_gaussianRegularProcess (l i))).mul
      (measurable_realSign.comp (measurable_gaussianRegularProcess (r i)))
  have hi (U : Finset ι) : Integrable (fun ω => ∏ i ∈ U,P i ω) gaussianCoefficientMeasure := by
    apply (integrable_const (1:ℝ)).mono'
      (Finset.measurable_prod _ (fun i _ => hm i)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs,Finset.abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro i _
    dsimp only [P]
    rw [abs_mul]
    exact mul_le_one₀ (abs_realSign_le_one _) (abs_nonneg _) (abs_realSign_le_one _)
  have hI (U : Finset ι) : Integrable (fun ω => ∏ i ∈ U, p i*P i ω) gaussianCoefficientMeasure := by
    simpa only [Finset.prod_mul_distrib] using (hi U).const_mul (∏ i ∈ U,p i)
  have hP (U : Finset ι) :
      pairedMatrixPfaffianOn U (-B) = ∫ ω, ∏ i ∈ U,p i*P i ω ∂gaussianCoefficientMeasure := by
    have he : (∏ i ∈ U,p i) = (-1:ℝ)^U.card*(∏ i ∈ U,(d i)^2) := by
      calc
        _ = ∏ i ∈ U, (-1:ℝ)*(d i)^2 := Finset.prod_congr rfl (fun i _ => by
          dsimp only [p]
          rw [neg_one_mul])
        _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]
    rw [pairedMatrixPfaffianOn_neg_weighted U B hB,
      pairedMatrixPfaffianOn_pairScaledMatrix U d A hA,pairedMatrixPfaffianOn_gaussianPairSign U l r h hsep]
    simp only [Finset.prod_mul_distrib,integral_const_mul,he,mul_assoc,P]
  simp_rw [sub_eq_add_neg,← neg_mul]
  change pairedMatrixPfaffianOn S (-B+∑ i ∈ S,c i • pairedSkewEdge i) =
    ∫ ω, ∏ i ∈ S,(c i+p i*P i ω) ∂gaussianCoefficientMeasure
  rw [pairedMatrixPfaffianOn_pair_expansion S S Finset.Subset.rfl _ hBs]
  simp_rw [hP,Finset.prod_add]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro U _
    exact (integral_const_mul _ _).symm
  · intro U _
    exact (hI (S \ U)).const_mul _

end KacLimitSet2611
