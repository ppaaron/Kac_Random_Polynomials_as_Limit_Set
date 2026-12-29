import KacLimitSet2611.ComplexGridPgfIdentity
import KacLimitSet2611.ComplexGridFredholm

/-! The scalar and endpoint factors of the complex finite-grid generating
determinant. -/
open MeasureTheory Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

private theorem gaussianGrid_real_rank_products (L : ℝ) (m : ℕ) :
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
  let H := gaussianSmoothNodeMatrix x
  let S := cellSignMatrix (m+1)
  let T := gaussianDiscreteWienerHopfMatrix x
  let g := gaussianGridEndpointIncrement x (x 0)
  let h := gaussianGridEndpointIncrement x (x (Fin.last (m+1)))
  let C := cellLeftEndpointMatrix (m+1)
  let E := cellRightEndpointMatrix (m+1)
  have hg : D*H*C.transpose = vecMulVec g (fun _ => 1) := gaussianGridEndpointIncrement_eq_column x 0
  have hh : D*H*E.transpose = vecMulVec h (fun _ => 1) :=
    gaussianGridEndpointIncrement_eq_column x (Fin.last _)
  change D*H*D.transpose*S = (4:ℝ) • T-vecMulVec (g+h) (fun _ => 1) ∧
    (D*H*D.transpose) *ᵥ (fun _ => 1) = h-g
  constructor
  · rw [Matrix.mul_assoc,cellDifferenceMatrix_transpose_mul_sign,Matrix.mul_sub,Matrix.mul_sub,
      Matrix.mul_smul,hg,hh,add_vecMulVec]
    simp only [T,gaussianDiscreteWienerHopfMatrix,smul_smul]
    module
  · let W : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of (fun _ _ => 1)
    have hw : D*H*D.transpose*W = vecMulVec (h-g) (fun _ => 1) := by
      rw [Matrix.mul_assoc,cellDifferenceMatrix_transpose_mul_ones,Matrix.mul_sub,hh,hg]
      ext i j
      simp [vecMulVec_apply]
    funext i
    have he := congrFun (congrFun hw i) 0
    simpa only [mul_apply,W,of_apply,mul_one,mulVec,dotProduct,Pi.sub_apply,vecMulVec_apply] using he

private theorem cast_rank_products {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A S T : Matrix ι ι ℝ) (g h : ι → ℝ)
    (hAS : A*S = (4:ℝ) • T-vecMulVec (g+h) (fun _ => 1))
    (hAv : A *ᵥ (fun _ => 1) = h-g) :
    (A.map Complex.ofReal)*(S.map Complex.ofReal) =
      (4:ℂ) • T.map Complex.ofReal - vecMulVec
        ((fun i => (g i:ℂ))+(fun i => (h i:ℂ))) (fun _ => 1) ∧
      (A.map Complex.ofReal) *ᵥ (fun _ => 1) = (fun i => (h i:ℂ))-(fun i => (g i:ℂ)) := by
  constructor
  · let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
    have he := congrArg φ hAS
    change φ (A*S) = _ at he
    rw [map_mul] at he
    refine he.trans ?_
    ext i j
    change Complex.ofReal (((4:ℝ) • T-vecMulVec (g+h) (fun _ => (1:ℝ)) : Matrix ι ι ℝ) i j) = _
    simp [sub_apply,vecMulVec_apply,Pi.add_apply,smul_apply,smul_eq_mul]
  · funext i
    have he := RingHom.map_mulVec Complex.ofRealHom A (fun _ => 1) i
    rw [hAv] at he
    simpa [Pi.sub_apply] using he.symm

theorem gaussianGrid_countPgf_sq_factor_complex {L : ℝ} (hL : 0 < L) (m : ℕ) (z : ℂ)
    (hR : IsUnit (complexGridScalarDet L m (z^2-1))) :
    let x := gaussianUniformNodes L m
    let p := (1-z)/2
    let R := 1+(z^2-1) • (gaussianDiscreteWienerHopfMatrix x).map Complex.ofReal
    let S := (cellSignMatrix (m+1)).map Complex.ofReal
    let g := fun i => (gaussianGridEndpointIncrement x (x 0) i : ℂ)
    let h := fun i => (gaussianGridEndpointIncrement x (x (Fin.last (m+1))) i : ℂ)
    (countPgf gaussianCoefficientMeasure (gaussianGridSignCount 0 L m) z)^2 =
      R.det*(1+EndpointFactor.updateV₁ p g S*R⁻¹*EndpointFactor.updateU₁ p g h+
        EndpointFactor.updateV₂ g*EndpointFactor.updateU₂ p).det := by
  dsimp only
  let x := gaussianUniformNodes L m
  let p := (1-z)/2
  let D := cellDifferenceMatrix (m+1)
  let B := D*gaussianSmoothNodeMatrix x*D.transpose
  let S := cellSignMatrix (m+1)
  let T := gaussianDiscreteWienerHopfMatrix x
  let g := gaussianGridEndpointIncrement x (x 0)
  let h := gaussianGridEndpointIncrement x (x (Fin.last (m+1)))
  have hq : 4*p*(p-1) = z^2-1 := by dsimp only [p]; ring
  obtain ⟨hs,hb⟩ := gaussianGrid_real_rank_products L m
  obtain ⟨hs',hb'⟩ := cast_rank_products B S T g h hs hb
  have hr : IsUnit (1+(4*p*(p-1)) • T.map Complex.ofReal).det := by
    rw [hq]
    exact hR
  have hf := EndpointFactor.det_reduced_endpoint p (B.map Complex.ofReal) (S.map Complex.ofReal)
    (T.map Complex.ofReal) (fun i => (g i:ℂ)) (fun i => (h i:ℂ)) hs' hb' hr
  rw [gaussianGrid_countPgf_sq_eq_reduced_det hL m]
  rw [hq] at hf
  exact hf

end KacLimitSet2611
