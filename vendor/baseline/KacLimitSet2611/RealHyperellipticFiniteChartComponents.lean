import KacLimitSet2611.RealHyperellipticOpenCharts
import KacLimitSet2611.RealAffineCurveComponentCount

/-! Moving an affine chart by an embedding preserves its components.
A real branch point in each component yields finiteness. -/
open Polynomial Set Topology

namespace KacLimitSet2611

private theorem image_connectedComponent_eq_of_embedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (x : X) :
    f '' connectedComponent x=connectedComponentIn (range f) (f x) := by
  let T := connectedComponentIn (range f) (f x)
  have h₁ : f '' (connectedComponent x)⊆T := by
    have h := hf.continuous.image_connectedComponentIn_subset (s:=(univ:Set X)) (mem_univ x)
    simpa only [connectedComponentIn_univ,image_univ] using h
  have h₂ : T⊆f '' connectedComponent x := by
    let S := f ⁻¹' T
    have he : f '' S=T := by
      unfold S
      rw [image_preimage_eq_inter_range,inter_eq_left.mpr (connectedComponentIn_subset _ _)]
    have hP : IsPreconnected S := hf.isInducing.isPreconnected_image.mp (by
      rw [he]
      exact isPreconnected_connectedComponentIn)
    have hX : x∈S := mem_connectedComponentIn (mem_range_self x)
    rw [←he]
    exact image_mono (hP.subset_connectedComponent hX)
  exact Subset.antisymm h₁ h₂

private theorem bijOn_image_connectedComponents_of_embedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsEmbedding f) :
    BijOn (fun J => f '' J) (connectedComponentsOfSet (univ : Set X))
      (connectedComponentsOfSet (range f)) := by
  refine ⟨?_,?_,?_⟩
  · rintro J ⟨x,_,rfl⟩
    refine ⟨f x,mem_range_self x,?_⟩
    simpa only [connectedComponentIn_univ] using image_connectedComponent_eq_of_embedding hf x
  · intro J _ K _ h
    have he := congrArg (fun S => f ⁻¹' S) h
    change f ⁻¹' (f '' J)=f ⁻¹' (f '' K) at he
    rwa [preimage_image_eq _ hf.injective,preimage_image_eq _ hf.injective] at he
  · rintro J ⟨y,⟨x,rfl⟩,rfl⟩
    refine ⟨connectedComponentIn univ x,⟨x,mem_univ _,rfl⟩,?_⟩
    simpa only [connectedComponentIn_univ] using image_connectedComponent_eq_of_embedding hf x

private theorem finite_connectedComponents_realAffineHyperellipticCurve {p : ℝ[X]}
    (hp : p.Separable) (hR : ∃ a, p.IsRoot a) :
    (connectedComponentsOfSet (realAffineHyperellipticCurve p)).Finite := by
  let B := polynomialNonnegativeBase p
  let F := connectedComponentsOfSet B
  let S : Set ℝ := p.roots.toFinset
  have hF : F⊆(connectedComponentIn B) '' S := by
    rintro K ⟨x,hx,rfl⟩
    obtain ⟨a,ha,hA⟩ := exists_root_in_polynomialNonnegativeComponent hp hR hx
    exact ⟨a,Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr hA),
      (connectedComponentIn_eq ha).symm⟩
  have hFin := ((Finset.finite_toSet p.roots.toFinset).image (connectedComponentIn B)).subset hF
  have hBij := realAffineCurveOver_bijOn_connectedComponents hp hR
  exact (hFin.image (realAffineCurveOver p)).subset hBij.surjOn

theorem finite_and_count_realHyperellipticFiniteChart_components {p : ℝ[X]}
    (hp : p.Separable) (hR : ∃ a, p.IsRoot a) :
    (connectedComponentsOfSet (range (realHyperellipticFiniteChart p))).Finite ∧
    (connectedComponentsOfSet (range (realHyperellipticFiniteChart p))).ncard=
      (connectedComponentsOfSet (realAffineHyperellipticCurve p)).ncard := by
  let A := RealHyperellipticAffineChart p
  let X := connectedComponentsOfSet (univ : Set A)
  let Y := connectedComponentsOfSet (realAffineHyperellipticCurve p)
  let Z := connectedComponentsOfSet (range (realHyperellipticFiniteChart p))
  have he : range (Subtype.val : A → ℝ×ℝ)=realAffineHyperellipticCurve p := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨mem_univ _,x.property⟩
    · intro h
      exact ⟨⟨z,h.2⟩,rfl⟩
  have hXY : BijOn (fun J => (Subtype.val : A → ℝ×ℝ) '' J) X Y := by
    rw [←show connectedComponentsOfSet (range (Subtype.val : A → ℝ×ℝ))=Y from congrArg _ he]
    exact bijOn_image_connectedComponents_of_embedding IsEmbedding.subtypeVal
  have hXZ := bijOn_image_connectedComponents_of_embedding
    (isOpenEmbedding_realHyperellipticFiniteChart p).isEmbedding
  have hY : Y.Finite := finite_connectedComponents_realAffineHyperellipticCurve hp hR
  have hX : X.Finite := hY.of_injOn hXY.mapsTo hXY.injOn
  have hZ : Z.Finite := (hX.image _).subset hXZ.surjOn
  exact ⟨hZ,hXZ.ncard_eq.symm.trans hXY.ncard_eq⟩

end KacLimitSet2611
