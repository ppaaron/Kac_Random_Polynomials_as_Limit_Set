import KacLimitSet2611.GaussianGridPfaffian
import KacLimitSet2611.GaussianGridWienerHopfApproximation
import KacLimitSet2611.EndpointRankCorrection

/-! Factorization of the squared Gaussian grid mgf into a scalar determinant
and a two-dimensional endpoint correction. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

private theorem sum_pairedSkewEdge_apply {N : ℕ} (i j : Fin N) (s t : Fin 2) :
    (∑ a : Fin N, pairedSkewEdge a (i,s) (j,t)) =
      (1 : Matrix (Fin N) (Fin N) ℝ) i j *
        ((if s=0 ∧ t=1 then 1 else 0)-(if t=0 ∧ s=1 then 1 else 0)) := by
  by_cases hij : i = j
  · subst j
    have he (a : Fin N) : pairedSkewEdge a (i,s) (i,t) =
        if a=i then ((if s=0 ∧ t=1 then (1:ℝ) else 0)-(if t=0 ∧ s=1 then 1 else 0)) else 0 := by
      by_cases ha : a=i
      · subst a
        simp [pairedSkewEdge]
      · simp [pairedSkewEdge, ha, Ne.symm ha]
    simp_rw [he]
    simp
  · have he (a : Fin N) : pairedSkewEdge a (i,s) (j,t) = 0 := by
      by_cases hi : i=a <;> by_cases hj : j=a <;> simp_all [pairedSkewEdge]
    simp [he, hij]

private theorem sum_pairedSkewEdge_blocks (N : ℕ) :
    (∑ a : Fin N, pairedSkewEdge a).submatrix
      (endpointBlockEquiv (Fin N)) (endpointBlockEquiv (Fin N)) = pairSymplectic := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [endpointBlockEquiv, pairSymplectic, Matrix.sum_apply, sum_pairedSkewEdge_apply]

theorem gaussianGrid_sign_count_mgf_sq_reduced {L : ℝ} (hL : 0 < L) (m : ℕ) (θ : ℝ) :
    let x := gaussianUniformNodes L m
    let p := (1-Real.exp θ)/2
    let D := cellDifferenceMatrix (m+1)
    let S := cellSignMatrix (m+1)
    let H := gaussianSmoothNodeMatrix x
    let B := D*H*D.transpose
    let g := gaussianGridEndpointIncrement x (x 0)
    (mgf (fun ω => (gaussianGridSignCount 0 L m ω : ℝ)) gaussianCoefficientMeasure θ)^2 =
      (fromBlocks (1-p • vecMulVec g (fun _ => 1)) (-(p • B)) ((p-1) • S)
        (1-p • vecMulVec (fun _ => 1) g)).det := by
  dsimp only
  let x := gaussianUniformNodes L m
  let p := (1-Real.exp θ)/2
  let D := cellDifferenceMatrix (m+1)
  let P := cellAverageMatrix (m+1)
  let C := cellLeftEndpointMatrix (m+1)
  let S := cellSignMatrix (m+1)
  let H := gaussianSmoothNodeMatrix x
  let E := endpointBlockEquiv (Fin (m+1))
  let g := gaussianGridEndpointIncrement x (x 0)
  rw [gaussianGrid_sign_count_mgf_sq_eq_det hL.le, ← det_submatrix_equiv_self E]
  have hm : (gaussianGridGeneratingMatrix 0 L m θ).submatrix E E =
      (1-p) • pairSymplectic+p • ((fromRows
        (nodeSelectionMatrix (Fin.castSucc : Fin (m+1) → Fin (m+2))) (nodeSelectionMatrix Fin.succ)) *
        H * (fromRows (nodeSelectionMatrix (Fin.castSucc : Fin (m+1) → Fin (m+2)))
          (nodeSelectionMatrix Fin.succ)).transpose + fromBlocks S (S+1) (S-1) S) := by
    change (p • (gaussianPairSignMatrix (fun i : Fin (m+1) => x i.castSucc) (fun i => x i.succ)) +
      ∑ i : Fin (m+1), (1-p) • pairedSkewEdge i).submatrix E E = _
    rw [← Finset.smul_sum]
    change p • ((gaussianPairSignMatrix (fun i : Fin (m+1) => x i.castSucc) (fun i => x i.succ)).submatrix E E) +
      (1-p) • ((∑ i : Fin (m+1), pairedSkewEdge i).submatrix E E) = _
    rw [show (∑ i : Fin (m+1), pairedSkewEdge i).submatrix E E = pairSymplectic from
      sum_pairedSkewEdge_blocks (m+1)]
    rw [show (gaussianPairSignMatrix (fun i : Fin (m+1) => x i.castSucc) (fun i => x i.succ)).submatrix E E =
      _ from gaussianPairSignMatrix_grid_blocks x]
    exact add_comm _ _
  rw [hm]
  have ht := det_endpoint_grid_to_derived p (nodeSelectionMatrix (Fin.castSucc : Fin (m+1) → Fin (m+2)))
    (nodeSelectionMatrix Fin.succ) H S
  dsimp only at ht
  rw [← cellDifferenceMatrix_eq_selection, ← cellAverageMatrix_eq_selection] at ht
  rw [ht, derivedKernel_det_of_primitive p D P C H (cellIntegralMatrix (m+1)) S
    (cellAverageMatrix_eq_integral_add_endpoint (m+1)) rfl (gaussianSmoothNodeMatrix_endpoint_quad_zero x)]
  have hg : D*H*C.transpose = vecMulVec g (fun _ => 1) := gaussianGridEndpointIncrement_eq_column x 0
  have hG : C*H*D.transpose = -vecMulVec (fun _ => 1) g := by
    have h := congrArg transpose hg
    simp only [transpose_mul, transpose_transpose, transpose_vecMulVec, gaussianSmoothNodeMatrix_skew,
      Matrix.mul_neg, Matrix.neg_mul, H, Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc]
    exact neg_eq_iff_eq_neg.mp h
  rw [hg, hG, smul_neg, ← sub_eq_add_neg]

private theorem gaussianGrid_rank_products (L : ℝ) (m : ℕ) :
    let x := gaussianUniformNodes L m
    let D := cellDifferenceMatrix (m+1)
    let H := gaussianSmoothNodeMatrix x
    let B := D*H*D.transpose
    let S := cellSignMatrix (m+1)
    let T := gaussianDiscreteWienerHopfMatrix x
    let g := gaussianGridEndpointIncrement x (x 0)
    let h := gaussianGridEndpointIncrement x (x (Fin.last (m+1)))
    B*S = (4:ℝ) • T-vecMulVec (g+h) (fun _ => 1) ∧ B *ᵥ (fun _ => 1) = h-g := by
  dsimp only
  let x := gaussianUniformNodes L m
  let D := cellDifferenceMatrix (m+1)
  let P := cellAverageMatrix (m+1)
  let C := cellLeftEndpointMatrix (m+1)
  let E := cellRightEndpointMatrix (m+1)
  let W : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of (fun _ _ => 1)
  let H := gaussianSmoothNodeMatrix x
  let B := D*H*D.transpose
  let S := cellSignMatrix (m+1)
  let T := gaussianDiscreteWienerHopfMatrix x
  let g := gaussianGridEndpointIncrement x (x 0)
  let h := gaussianGridEndpointIncrement x (x (Fin.last (m+1)))
  have hg : D*H*C.transpose = vecMulVec g (fun _ => 1) := gaussianGridEndpointIncrement_eq_column x 0
  have hh : D*H*E.transpose = vecMulVec h (fun _ => 1) :=
    gaussianGridEndpointIncrement_eq_column x (Fin.last _)
  change B*S = (4:ℝ) • T-vecMulVec (g+h) (fun _ => 1) ∧ B *ᵥ (fun _ => 1) = h-g
  constructor
  · change D*H*D.transpose*S = _
    rw [Matrix.mul_assoc, cellDifferenceMatrix_transpose_mul_sign, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_smul, hg, hh, add_vecMulVec]
    simp only [T, gaussianDiscreteWienerHopfMatrix, smul_smul]
    module
  · have hw : B*W = vecMulVec (h-g) (fun _ => 1) := by
      change D*H*D.transpose*W = _
      rw [Matrix.mul_assoc, cellDifferenceMatrix_transpose_mul_ones, Matrix.mul_sub, hh, hg]
      ext a b
      simp [vecMulVec_apply]
    funext i
    have hi := congrFun (congrFun hw i) 0
    simpa only [mul_apply, W, of_apply, mul_one, mulVec, dotProduct, Pi.sub_apply, vecMulVec_apply] using hi

theorem gaussianGrid_sign_count_mgf_sq_factor {L : ℝ} (hL : 0 < L) (m : ℕ) (θ : ℝ)
    (hunit : IsUnit (1+(Real.exp (2*θ)-1) •
      gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).det) :
    let x := gaussianUniformNodes L m
    let p := (1-Real.exp θ)/2
    let T := gaussianDiscreteWienerHopfMatrix x
    let R := 1+(Real.exp (2*θ)-1) • T
    let g := gaussianGridEndpointIncrement x (x 0)
    let h := gaussianGridEndpointIncrement x (x (Fin.last (m+1)))
    (mgf (fun ω => (gaussianGridSignCount 0 L m ω : ℝ)) gaussianCoefficientMeasure θ)^2 =
      R.det * (1+endpointUpdateV₁ p g (cellSignMatrix (m+1))*R⁻¹*endpointUpdateU₁ p g h+
        endpointUpdateV₂ g*endpointUpdateU₂ p).det := by
  dsimp only
  have hq : 4*((1-Real.exp θ)/2)*((1-Real.exp θ)/2-1) = Real.exp (2*θ)-1 := by
    rw [show 2*θ = θ+θ by ring, Real.exp_add]
    ring
  rw [gaussianGrid_sign_count_mgf_sq_reduced hL]
  obtain ⟨hBS,hBe⟩ := gaussianGrid_rank_products L m
  rw [det_reduced_endpoint_rank_two _ _ _ _ _ _ hBS hBe (by rw [hq]; exact hunit), hq]

end KacLimitSet2611
