import KacLimitSet2611.RealHyperellipticOpenCharts
import KacLimitSet2611.PolynomialSignAtChartOrigin
import KacLimitSet2611.PolynomialPositiveComponents

/-! Near the infinity fiber, the overlap is covered by at most four
preconnected half-graphs. Every infinity point is joined to an affine
point by one of the square-root graphs. -/
open Polynomial Set Topology

namespace KacLimitSet2611

private noncomputable def reciprocalRootGraph (q : ℝ[X]) (positive : Bool)
    (x : polynomialNonnegativeBase q) : RealHyperellipticAffineChart q :=
  ⟨(x.val,if positive then Real.sqrt (q.eval x) else -Real.sqrt (q.eval x)),by
    cases positive <;> simp [Real.sq_sqrt x.property]⟩

private theorem continuous_reciprocalRootGraph (q : ℝ[X]) (positive : Bool) :
    Continuous (reciprocalRootGraph q positive) := by
  have h₁ : Continuous (Subtype.val : polynomialNonnegativeBase q → ℝ) := continuous_subtype_val
  have h₂ := Real.continuous_sqrt.comp (q.continuous.comp h₁)
  cases positive
  · exact (h₁.prodMk h₂.neg).subtype_mk _
  · exact (h₁.prodMk h₂).subtype_mk _

private theorem exists_reciprocalRootGraph_representation (q : ℝ[X])
    (a : RealHyperellipticAffineChart q) :
    ∃ (x : polynomialNonnegativeBase q) (s : Bool), x.val=a.val.1 ∧
      reciprocalRootGraph q s x=a := by
  have h : 0≤q.eval a.val.1 := by rw [←a.property]; positivity
  let x : polynomialNonnegativeBase q := ⟨a.val.1,h⟩
  have hsq : a.val.2^2=(Real.sqrt (q.eval a.val.1))^2 :=
    a.property.trans (Real.sq_sqrt h).symm
  have hZ : (a.val.2-Real.sqrt (q.eval a.val.1))*(a.val.2+Real.sqrt (q.eval a.val.1))=0 := by
    nlinarith only [hsq]
  rcases mul_eq_zero.mp hZ with hP | hN
  · exact ⟨x,true,rfl,Subtype.ext (Prod.ext rfl (sub_eq_zero.mp hP).symm)⟩
  · exact ⟨x,false,rfl,Subtype.ext (Prod.ext rfl (eq_neg_of_add_eq_zero_left hN).symm)⟩

theorem exists_realHyperelliptic_open_infinity_cover {p : ℝ[X]} (hp : p≠0) :
    let U := range (realHyperellipticFiniteChart p)
    ∃ V : Set (RealHyperellipticTwoChartSpace p), IsOpen V ∧ U∪V=univ ∧
      (∀ z : RealHyperellipticTwoChartSpace p, ∃ a∈U, a∈connectedComponent z) ∧
      ∃ W : Fin 4 → Set (RealHyperellipticTwoChartSpace p),
        (∀ i, IsPreconnected (W i)) ∧ (∀ i, W i⊆U) ∧ U∩V⊆⋃ i, W i := by
  let q := realHyperellipticInfinityPolynomial p
  let U := range (realHyperellipticFiniteChart p)
  let D := polynomialNonnegativeBase q
  let g := realHyperellipticReciprocalChart p
  have hZ : q.eval 0≠0 ∨ q.derivative.eval 0≠0 := by
    have hL := leadingCoeff_ne_zero.mpr hp
    rcases Nat.mod_two_eq_zero_or_one p.natDegree with he | ho
    · left
      change (realHyperellipticInfinityPolynomial p).eval 0≠0
      rw [realHyperellipticInfinity_eval_zero_of_even p he]
      exact hL
    · right
      change (realHyperellipticInfinityPolynomial p).derivative.eval 0≠0
      rw [(realHyperellipticInfinity_simple_branch_at_zero_of_odd p ho).2]
      exact hL
  obtain ⟨ε,hε,left,right,hL,hR,hAct⟩ := exists_polynomial_nonnegative_side_flags hZ
  let V := g '' {z : RealHyperellipticAffineChart q | |z.val.1|<ε}
  have hV : IsOpen V :=
    (isOpenEmbedding_realHyperellipticReciprocalChart p).isOpenMap _
      (isOpen_lt (continuous_fst.comp continuous_subtype_val).abs continuous_const)
  have hUV : U∪V=univ := by
    apply eq_univ_of_forall
    intro z
    refine Quotient.inductionOn z (fun a => ?_)
    rcases a with a | a
    · exact Or.inl ⟨a,rfl⟩
    · by_cases h : a.val.1=0
      · exact Or.inr ⟨a,by change |a.val.1|<ε; rwa [h,abs_zero],rfl⟩
      · exact Or.inl ((realHyperellipticReciprocalChart_mem_finite_iff p a).mpr h)
  let G (s : Bool) := g ∘ reciprocalRootGraph q s
  have hG (s : Bool) : Continuous (G s) :=
    (continuous_realHyperellipticReciprocalChart p).comp (continuous_reciprocalRootGraph q s)
  have hPre (J : Set ℝ) (hJ : J⊆D) (hP : IsPreconnected J) (s : Bool) :
      IsPreconnected (G s '' ((Subtype.val : D → ℝ) ⁻¹' J)) := by
    have hh : IsPreconnected ((Subtype.val : D → ℝ) ⁻¹' J) := by
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rwa [Subtype.image_preimage_coe,inter_eq_right.mpr hJ]
    exact hh.image _ (hG s).continuousOn
  have hHit : ∀ z : RealHyperellipticTwoChartSpace p, ∃ a∈U, a∈connectedComponent z := by
    intro z
    refine Quotient.inductionOn z (fun y => ?_)
    rcases y with a | a
    · exact ⟨realHyperellipticFiniteChart p a,⟨a,rfl⟩,mem_connectedComponent⟩
    · change ∃ b∈U, b∈connectedComponent (g a)
      by_cases hN : a.val.1≠0
      · exact ⟨g a,(realHyperellipticReciprocalChart_mem_finite_iff p a).mpr hN,mem_connectedComponent⟩
      have hz : a.val.1=0 := not_ne_iff.mp hN
      obtain ⟨x,s,hx,ha⟩ := exists_reciprocalRootGraph_representation q a
      have hx₀ : x.val=0 := hx.trans hz
      have hD₀ : 0≤q.eval 0 := by simpa only [hx₀] using x.property
      obtain ⟨t,ht,hK⟩ : ∃ t : ℝ, t≠0 ∧ uIcc (0:ℝ) t⊆D := by
        rcases hAct hD₀ with hleft | hright
        · refine ⟨-ε/2,by linarith,?_⟩
          rw [uIcc_of_ge (show -ε/2≤(0:ℝ) by linarith)]
          intro y hy
          rcases lt_or_eq_of_le hy.2 with hn | he
          · exact (hL y ⟨(show -ε≤-ε/2 by linarith).trans hy.1,hn⟩).mpr hleft
          · simpa only [he] using hD₀
        · refine ⟨ε/2,by linarith,?_⟩
          rw [uIcc_of_le (half_pos hε).le]
          intro y hy
          rcases lt_or_eq_of_le hy.1 with hn | he
          · exact (hR y ⟨hn,hy.2.trans (by linarith)⟩).mpr hright
          · simpa only [←he] using hD₀
      let J := uIcc (0:ℝ) t
      let y : D := ⟨t,hK right_mem_uIcc⟩
      have hPC : IsPreconnected J := isPreconnected_uIcc
      have hP := hPre J hK hPC s
      have hg : g a∈G s '' ((Subtype.val : D → ℝ) ⁻¹' J) :=
        ⟨x,by change x.val∈J; rw [hx₀]; exact left_mem_uIcc,congrArg g ha⟩
      have hY : G s y∈U :=
        (realHyperellipticReciprocalChart_mem_finite_iff p _).mpr ht
      exact ⟨G s y,hY,hP.subset_connectedComponent hg ⟨y,right_mem_uIcc,rfl⟩⟩
  let J (b : Bool) := (if b then Ioc (0:ℝ) ε else Ico (-ε) 0)∩D
  have hJsub (b : Bool) : J b⊆D := inter_subset_right
  have hJ (b : Bool) : IsPreconnected (J b) := by
    cases b
    · have he : J false=if left then Ico (-ε) 0 else ∅ := by
        ext x
        change (x∈Ico (-ε) 0 ∧ 0≤q.eval x) ↔ x∈(if left then Ico (-ε) 0 else ∅)
        by_cases hx : x∈Ico (-ε) 0
        · rw [hL x hx]
          cases left <;> simp [hx]
        · cases left <;> simp [hx]
      rw [he]
      cases left
      · exact isPreconnected_empty
      · exact isPreconnected_Ico
    · have he : J true=if right then Ioc (0:ℝ) ε else ∅ := by
        ext x
        change (x∈Ioc 0 ε ∧ 0≤q.eval x) ↔ x∈(if right then Ioc (0:ℝ) ε else ∅)
        by_cases hx : x∈Ioc 0 ε
        · rw [hR x hx]
          cases right <;> simp [hx]
        · cases right <;> simp [hx]
      rw [he]
      cases right
      · exact isPreconnected_empty
      · exact isPreconnected_Ioc
  let e : Fin 4 ≃ Bool×Bool := Fintype.equivOfCardEq (by simp)
  let W (i : Fin 4) := G (e i).2 '' ((Subtype.val : D → ℝ) ⁻¹' J (e i).1)
  refine ⟨V,hV,hUV,hHit,W,fun i => hPre (J (e i).1) (hJsub _) (hJ _) _,?_,?_⟩
  · intro i z hz
    obtain ⟨x,hx,rfl⟩ := hz
    have hx' : x.val∈(if (e i).1 then Ioc (0:ℝ) ε else Ico (-ε) 0)∩D := hx
    have he : x.val≠0 := by
      have hh := hx'.1
      split at hh
      · exact hh.1.ne'
      · exact hh.2.ne
    exact (realHyperellipticReciprocalChart_mem_finite_iff p _).mpr he
  · rintro z ⟨hz,⟨a,ha,rfl⟩⟩
    have ha₁ : |a.val.1|<ε := ha
    have ha₀ := (realHyperellipticReciprocalChart_mem_finite_iff p a).mp hz
    obtain ⟨x,s,hx,hEq⟩ := exists_reciprocalRootGraph_representation q a
    rcases lt_or_gt_of_ne ha₀ with hneg | hpos
    · apply mem_iUnion.mpr
      refine ⟨e.symm (false,s),?_⟩
      simp only [W,e.apply_symm_apply]
      refine ⟨x,?_,congrArg g hEq⟩
      refine ⟨?_,x.property⟩
      rw [hx]
      exact ⟨(abs_lt.mp ha₁).1.le,hneg⟩
    · apply mem_iUnion.mpr
      refine ⟨e.symm (true,s),?_⟩
      simp only [W,e.apply_symm_apply]
      refine ⟨x,?_,congrArg g hEq⟩
      refine ⟨?_,x.property⟩
      rw [hx]
      exact ⟨hpos,(abs_lt.mp ha₁).2.le⟩

end KacLimitSet2611
