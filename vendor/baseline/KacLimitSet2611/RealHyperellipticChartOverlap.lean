import KacLimitSet2611.RealHyperellipticInfinityChart

/-! The two real affine charts have a homeomorphic overlap, with the same
weight in both directions of the reciprocal coordinate transition. -/
open Polynomial

namespace KacLimitSet2611

abbrev RealHyperellipticChartOverlap (p : ℝ[X]) :=
  {z : ℝ×ℝ // z.1≠0 ∧ z.2^2=p.eval z.1}

noncomputable def reciprocalHyperellipticCoordinates (d : ℕ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (z.1⁻¹,z.2/z.1^d)

theorem reciprocalHyperellipticCoordinates_involutive
    (d : ℕ) (z : ℝ×ℝ) (hz : z.1≠0) :
    reciprocalHyperellipticCoordinates d (reciprocalHyperellipticCoordinates d z)=z := by
  apply Prod.ext
  · simp [reciprocalHyperellipticCoordinates]
  · change z.2/z.1^d/(z.1⁻¹)^d=z.2
    rw [inv_pow,div_inv_eq_mul,div_mul_cancel₀ _ (pow_ne_zero _ hz)]

private theorem continuous_reciprocalHyperellipticCoordinates
    (d : ℕ) (p : ℝ[X]) :
    Continuous (fun z : RealHyperellipticChartOverlap p => reciprocalHyperellipticCoordinates d z.val) := by
  have h₁ : Continuous (fun z : RealHyperellipticChartOverlap p => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun z : RealHyperellipticChartOverlap p => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact (h₁.inv₀ (fun z => z.property.1)).prodMk
    (h₂.div (h₁.pow d) (fun z => pow_ne_zero _ z.property.1))

noncomputable def realHyperellipticChartOverlapHomeomorph (p : ℝ[X]) :
    RealHyperellipticChartOverlap p ≃ₜ
      RealHyperellipticChartOverlap (realHyperellipticInfinityPolynomial p) := by
  let q := realHyperellipticInfinityPolynomial p
  let d := (p.natDegree+1)/2
  let Q := reciprocalHyperellipticCoordinates d
  let f (z : RealHyperellipticChartOverlap p) : RealHyperellipticChartOverlap q :=
    ⟨Q z.val,inv_ne_zero z.property.1,
      (realHyperellipticInfinity_transition z.property.1).mpr z.property.2⟩
  let g (z : RealHyperellipticChartOverlap q) : RealHyperellipticChartOverlap p := by
    refine ⟨Q z.val,inv_ne_zero z.property.1,?_⟩
    apply (realHyperellipticInfinity_transition (p:=p) (x:=(Q z.val).1) (y:=(Q z.val).2)
      (inv_ne_zero z.property.1)).mp
    have he : Q (Q z.val)=z.val := reciprocalHyperellipticCoordinates_involutive d z.val z.property.1
    change (Q (Q z.val)).2^2=q.eval (Q (Q z.val)).1
    rw [he]
    exact z.property.2
  exact {
    toFun := f
    invFun := g
    left_inv := fun z => Subtype.ext (reciprocalHyperellipticCoordinates_involutive d z.val z.property.1)
    right_inv := fun z => Subtype.ext (reciprocalHyperellipticCoordinates_involutive d z.val z.property.1)
    continuous_toFun := (continuous_reciprocalHyperellipticCoordinates d p).subtype_mk _
    continuous_invFun := (continuous_reciprocalHyperellipticCoordinates d q).subtype_mk _
  }

end KacLimitSet2611
