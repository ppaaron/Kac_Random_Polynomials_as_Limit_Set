import KacLimitSet2611.PolynomialODEBasics
import KacLimitSet2611.RealAffineCurveFibers

/-! A bounded-below component of the nonnegative base begins at a
rising real root. Connectedness over the real line means convexity. -/
open Filter Metric Polynomial Set
open scoped Topology

namespace KacLimitSet2611

def polynomialNonnegativeBase (p : ℝ[X]) : Set ℝ := {x | 0≤p.eval x}

theorem isClosed_polynomialNonnegativeBase (p : ℝ[X]) :
    IsClosed (polynomialNonnegativeBase p) :=
  isClosed_le continuous_const p.continuous

theorem polynomialNonnegativeComponent_isLeast_iff
    {p : ℝ[X]} (hp : p.Separable) {a : ℝ} (ha : a∈polynomialNonnegativeBase p) :
    IsLeast (connectedComponentIn (polynomialNonnegativeBase p) a) a ↔
      p.IsRoot a ∧ 0<p.derivative.eval a := by
  let B := polynomialNonnegativeBase p
  let J := connectedComponentIn B a
  have hJ : IsPreconnected J := isPreconnected_connectedComponentIn
  have haJ : a∈J := mem_connectedComponentIn ha
  constructor
  · intro hLeast
    have hNo (r : ℝ) (hr : 0<r) (hI : Icc (a-r) a⊆B) : False := by
      have hpc : IsPreconnected (Icc (a-r) a) := Real.convex_iff_isPreconnected.mp (convex_Icc _ _)
      have hsub : Icc (a-r) a⊆J :=
        hpc.subset_connectedComponentIn ⟨by linarith,le_rfl⟩ hI
      have hcontra := hLeast.2 (hsub ⟨le_rfl,by linarith⟩)
      linarith
    have hRoot : p.IsRoot a := by
      by_contra hn
      have hn' : p.eval a≠0 := hn
      have hpos : 0<p.eval a := lt_of_le_of_ne ha hn'.symm
      have hN : ∀ᶠ x in 𝓝 a,0<p.eval x :=
        p.continuous.continuousAt.eventually (eventually_gt_nhds hpos)
      obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.mp hN
      refine hNo (d/2) (half_pos hd) (fun x hx => ?_)
      have hBall : x∈ball a d := by
        rw [mem_ball,Real.dist_eq]
        have hX : |x-a|≤d/2 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2,hd]⟩
        exact hX.trans_lt (by linarith)
      exact (show 0<p.eval x from hB hBall).le
    refine ⟨hRoot,?_⟩
    rcases lt_or_gt_of_ne (separablePolynomial_derivative_eval_ne_zero hp hRoot) with hD | hD
    · have hR : (-p).IsRoot a := by
        change (-p).eval a=0
        rw [eval_neg,show p.eval a=0 from hRoot,neg_zero]
      have hPos : 0<(-p).derivative.eval a := by rw [derivative_neg,eval_neg]; exact neg_pos.mpr hD
      obtain ⟨r,hr,c,hc,hSlope⟩ := exists_polynomial_restoring_slope hR hPos
      exfalso
      refine hNo r hr (fun x hx => ?_)
      rcases lt_or_eq_of_le hx.2 with hlt | heq
      · have hX : x∈Icc (a-r) (a+r) := ⟨hx.1,hx.2.trans (by linarith)⟩
        have hh := (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne))).trans_le (hSlope x hX)
        rw [eval_neg] at hh
        rcases mul_pos_iff.mp hh with h | h
        · exact False.elim ((sub_neg.mpr hlt).not_gt h.1)
        · exact (neg_neg_iff_pos.mp h.2).le
      · simpa only [heq] using ha
    · exact hD
  · rintro ⟨hR,hD⟩
    obtain ⟨r,hr,c,hc,hSlope⟩ := exists_polynomial_restoring_slope hR hD
    refine ⟨haJ,fun x hx => ?_⟩
    by_contra! hlt
    let y := max x (a-r/2)
    have hY : y<a := max_lt hlt (by linarith)
    have hyJ : y∈J := hJ.convex.ordConnected.out hx haJ
      ⟨le_max_left _ _,hY.le⟩
    have hy : y∈Icc (a-r) (a+r) :=
      ⟨(show a-r≤a-r/2 by linarith).trans (le_max_right _ _), hY.le.trans (by linarith)⟩
    have hP : 0≤p.eval y := (connectedComponentIn_subset B a hyJ)
    have hz := (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hY.ne))).trans_le (hSlope y hy)
    exact hz.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hY.le) hP)

theorem exists_isLeast_polynomialNonnegativeComponent {p : ℝ[X]} {x : ℝ}
    (hx : x∈polynomialNonnegativeBase p)
    (hB : BddBelow (connectedComponentIn (polynomialNonnegativeBase p) x)) :
    ∃ a, IsLeast (connectedComponentIn (polynomialNonnegativeBase p) x) a := by
  let B := polynomialNonnegativeBase p
  let J := connectedComponentIn B x
  have hJ : IsClosed J := by
    rw [show J=(Subtype.val : B → ℝ) '' connectedComponent (⟨x,hx⟩:B)
      from connectedComponentIn_eq_image hx]
    exact (isClosed_polynomialNonnegativeBase p).isClosedMap_subtype_val _ isClosed_connectedComponent
  have hxJ : x∈J := mem_connectedComponentIn hx
  exact ⟨sInf J,hJ.csInf_mem ⟨x,hxJ⟩ hB,fun y hy => csInf_le hB hy⟩

end KacLimitSet2611
