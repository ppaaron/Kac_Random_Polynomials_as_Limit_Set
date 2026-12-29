import KacLimitSet2611.PolynomialNonnegativeComponentCount
import KacLimitSet2611.PolynomialNonnegativeBranchPoint

/-! With a real branch point available, the real affine curve components
are exactly the inverse images of the nonnegative base components. -/
open Polynomial Set

namespace KacLimitSet2611

theorem realAffineCurveOver_bijOn_connectedComponents
    {p : ℝ[X]} (hp : p.Separable) (hR : ∃ a, p.IsRoot a) :
    BijOn (realAffineCurveOver p) (connectedComponentsOfSet (polynomialNonnegativeBase p))
      (connectedComponentsOfSet (realAffineHyperellipticCurve p)) := by
  let B := polynomialNonnegativeBase p
  let A := realAffineHyperellipticCurve p
  let C := connectedComponentsOfSet B
  let D := connectedComponentsOfSet A
  have hSub {J : Set ℝ} (hJ : J∈C) : J⊆B := by
    obtain ⟨x,_,rfl⟩ := hJ
    exact connectedComponentIn_subset _ _
  have hProj {J : Set ℝ} (hJ : J∈C) : Prod.fst '' realAffineCurveOver p J=J := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz.1
    · intro hx
      exact ⟨(x,Real.sqrt (p.eval x)),⟨hx,Real.sq_sqrt (hSub hJ hx)⟩,rfl⟩
  have hBranch {a : ℝ} (ha : p.IsRoot a) : (a,0)∈A :=
    ⟨mem_univ _,by simp [show p.eval a=0 from ha]⟩
  refine ⟨?_,?_,?_⟩
  · rintro J ⟨x,hx,rfl⟩
    obtain ⟨a,ha,hA⟩ := exists_root_in_polynomialNonnegativeComponent hp hR hx
    have he : connectedComponentIn B x=connectedComponentIn B a := connectedComponentIn_eq ha
    have hCover : realAffineCurveOver p (connectedComponentIn B a)=connectedComponentIn A (a,0) :=
      (realAffineHyperellipticCurve_component_of_branch_point p hA).symm
    rw [he,hCover]
    exact ⟨(a,0),hBranch hA,rfl⟩
  · intro J hJ K hK he
    rw [←hProj hJ,←hProj hK,he]
  · rintro K ⟨z,hz,rfl⟩
    have hx : z.1∈B := by
      change 0≤p.eval z.1
      have hq : z.2^2=p.eval z.1 := hz.2
      rw [←hq]
      positivity
    let J := connectedComponentIn B z.1
    obtain ⟨a,ha,hA⟩ := exists_root_in_polynomialNonnegativeComponent hp hR hx
    have he : J=connectedComponentIn B a := connectedComponentIn_eq ha
    have hCover : realAffineCurveOver p J=connectedComponentIn A (a,0) := by
      rw [he]
      exact (realAffineHyperellipticCurve_component_of_branch_point p hA).symm
    have hZ : z∈connectedComponentIn A (a,0) :=
      hCover ▸ (show z∈realAffineCurveOver p J from ⟨mem_connectedComponentIn hx,hz.2⟩)
    exact ⟨J,⟨z.1,hx,rfl⟩,hCover.trans (connectedComponentIn_eq hZ)⟩

theorem realAffineHyperelliptic_connectedComponentCount_half_error
    {p : ℝ[X]} (hp : p.Separable) (hR : ∃ a, p.IsRoot a) :
    |((connectedComponentsOfSet (realAffineHyperellipticCurve p)).ncard:ℝ)-
      (realRootCount p univ:ℝ)/2|≤3/2 := by
  rw [←(realAffineCurveOver_bijOn_connectedComponents hp hR).ncard_eq]
  exact polynomialNonnegativeComponentCount_half_error hp

end KacLimitSet2611
