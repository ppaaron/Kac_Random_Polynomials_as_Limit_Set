import KacLimitSet2611.RealHyperellipticTwoChartSpace

/-! Both charts embed openly into the glued real space.
Their relative connected components are preserved by the charts. -/
open Polynomial Set Topology

namespace KacLimitSet2611

private def affineOverlapInclusion (p : ℝ[X]) :
    RealHyperellipticChartOverlap p → RealHyperellipticAffineChart p :=
  fun z => ⟨z.val,z.property.2⟩

private theorem isOpenEmbedding_affineOverlapInclusion (p : ℝ[X]) :
    IsOpenEmbedding (affineOverlapInclusion p) := by
  let U := {z : RealHyperellipticAffineChart p | z.val.1≠0}
  have hU : IsOpen U :=
    (isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)).isOpen_compl
  let e : RealHyperellipticChartOverlap p ≃ₜ U := {
    toFun := fun z => ⟨affineOverlapInclusion p z,z.property.1⟩
    invFun := fun z => ⟨z.val.val,z.property,z.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val :
      Continuous (Subtype.val : RealHyperellipticChartOverlap p → ℝ×ℝ)).subtype_mk _).subtype_mk _
    continuous_invFun :=
      ((continuous_subtype_val : Continuous (Subtype.val : RealHyperellipticAffineChart p → ℝ×ℝ)).comp
        (continuous_subtype_val : Continuous (Subtype.val : U → RealHyperellipticAffineChart p))).subtype_mk _
  }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private theorem realHyperelliptic_open_overlap_transition (p : ℝ[X])
    (z : RealHyperellipticChartOverlap p) :
    realHyperellipticFiniteChart p (affineOverlapInclusion p z)=
      realHyperellipticReciprocalChart p
        (affineOverlapInclusion _ (realHyperellipticChartOverlapHomeomorph p z)) :=
  Quotient.sound ⟨z.property.1,rfl⟩

theorem isOpenEmbedding_realHyperellipticFiniteChart (p : ℝ[X]) :
    IsOpenEmbedding (realHyperellipticFiniteChart p) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_realHyperellipticFiniteChart p) (realHyperellipticFiniteChart_injective p) ?_
  intro U hU
  let q := realHyperellipticInfinityPolynomial p
  let A := RealHyperellipticAffineChart p
  let B := RealHyperellipticAffineChart q
  let e := realHyperellipticChartOverlapHomeomorph p
  let i := affineOverlapInclusion p
  let j := affineOverlapInclusion q
  let f := realHyperellipticFiniteChart p
  let g := realHyperellipticReciprocalChart p
  let π : A⊕B → RealHyperellipticTwoChartSpace p := Quotient.mk _
  have hC : IsCoinducing π := isQuotientMap_quotient_mk'.isCoinducing
  change IsOpen (f '' U)
  rw [←hC.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (f ⁻¹' (f '' U)) ∧ IsOpen (g ⁻¹' (f '' U))
  rw [preimage_image_eq U (realHyperellipticFiniteChart_injective p)]
  refine ⟨hU,?_⟩
  have hEq : g ⁻¹' (f '' U)=j '' ((i ∘ e.symm) ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      have hz : z.val.1≠0 :=
        (realHyperellipticReciprocalChart_mem_finite_iff p z).mp ⟨x,h⟩
      let v : RealHyperellipticChartOverlap q := ⟨z.val,hz,z.property⟩
      refine ⟨v,?_,rfl⟩
      have hT : f (i (e.symm v))=g z := by
        have hh := realHyperelliptic_open_overlap_transition p (e.symm v)
        change f (i (e.symm v))=g (j (e (e.symm v))) at hh
        rwa [e.apply_symm_apply] at hh
      have he := realHyperellipticFiniteChart_injective p (hT.trans h.symm)
      change i (e.symm v)∈U
      rwa [he]
    · rintro ⟨v,hv,rfl⟩
      refine ⟨i (e.symm v),hv,?_⟩
      have hh := realHyperelliptic_open_overlap_transition p (e.symm v)
      change f (i (e.symm v))=g (j (e (e.symm v))) at hh
      rwa [e.apply_symm_apply] at hh
  rw [hEq]
  exact (isOpenEmbedding_affineOverlapInclusion q).isOpenMap _
    (hU.preimage ((isOpenEmbedding_affineOverlapInclusion p).continuous.comp e.symm.continuous))

theorem isOpenEmbedding_realHyperellipticReciprocalChart (p : ℝ[X]) :
    IsOpenEmbedding (realHyperellipticReciprocalChart p) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_realHyperellipticReciprocalChart p) (realHyperellipticReciprocalChart_injective p) ?_
  intro U hU
  let q := realHyperellipticInfinityPolynomial p
  let A := RealHyperellipticAffineChart p
  let B := RealHyperellipticAffineChart q
  let e := realHyperellipticChartOverlapHomeomorph p
  let i := affineOverlapInclusion p
  let j := affineOverlapInclusion q
  let f := realHyperellipticFiniteChart p
  let g := realHyperellipticReciprocalChart p
  let π : A⊕B → RealHyperellipticTwoChartSpace p := Quotient.mk _
  have hC : IsCoinducing π := isQuotientMap_quotient_mk'.isCoinducing
  change IsOpen (g '' U)
  rw [←hC.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (f ⁻¹' (g '' U)) ∧ IsOpen (g ⁻¹' (g '' U))
  rw [preimage_image_eq U (realHyperellipticReciprocalChart_injective p)]
  refine ⟨?_,hU⟩
  have hEq : f ⁻¹' (g '' U)=i '' ((j ∘ e) ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      have hR : z.val.1≠0 ∧ x.val=reciprocalHyperellipticCoordinates ((p.natDegree+1)/2) z.val :=
        Quotient.exact h.symm
      let v : RealHyperellipticChartOverlap p := ⟨z.val,hR.1,z.property⟩
      refine ⟨v,?_,rfl⟩
      have hT : f z=g (j (e v)) := realHyperelliptic_open_overlap_transition p v
      have he := realHyperellipticReciprocalChart_injective p (hT.symm.trans h.symm)
      change j (e v)∈U
      rwa [he]
    · rintro ⟨v,hv,rfl⟩
      exact ⟨j (e v),hv,(realHyperelliptic_open_overlap_transition p v).symm⟩
  rw [hEq]
  exact (isOpenEmbedding_affineOverlapInclusion p).isOpenMap _
    (hU.preimage ((isOpenEmbedding_affineOverlapInclusion q).continuous.comp e.continuous))

end KacLimitSet2611
