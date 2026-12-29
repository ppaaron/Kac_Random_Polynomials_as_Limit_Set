import KacLimitSet2611.RealHyperellipticChartOverlap

/-! The real reciprocal charts glue to a compact topological space.
Both charts are the actual affine equations with the prescribed
transition on their common nonzero-coordinate part. -/
open Polynomial Set Topology

namespace KacLimitSet2611

abbrev RealHyperellipticAffineChart (p : ℝ[X]) :=
  {z : ℝ×ℝ // z.2^2=p.eval z.1}

private abbrev ChartSum (p : ℝ[X]) :=
  RealHyperellipticAffineChart p ⊕ RealHyperellipticAffineChart (realHyperellipticInfinityPolynomial p)

private def realHyperellipticChartRelation (p : ℝ[X]) : ChartSum p → ChartSum p → Prop
  | .inl z, .inl w => z=w
  | .inr z, .inr w => z=w
  | .inl z, .inr w | .inr w, .inl z =>
      z.val.1≠0 ∧ w.val=reciprocalHyperellipticCoordinates ((p.natDegree+1)/2) z.val

private def realHyperellipticChartSetoid (p : ℝ[X]) : Setoid (ChartSum p) where
  r := realHyperellipticChartRelation p
  iseqv := {
    refl := fun a => by cases a <;> rfl
    symm := fun {a b} h => by
      cases a <;> cases b <;> simp only [realHyperellipticChartRelation] at h ⊢
      · exact h.symm
      · exact h
      · exact h
      · exact h.symm
    trans := fun {a b c} h₁ h₂ => by
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          cases c <;> simp only [realHyperellipticChartRelation] at h₁ h₂ ⊢ <;> exact h₁ ▸ h₂
        | inr b =>
          cases c with
          | inl c =>
            simp only [realHyperellipticChartRelation] at h₁ h₂ ⊢
            apply Subtype.ext
            let d := (p.natDegree+1)/2
            have hh : reciprocalHyperellipticCoordinates d a.val=reciprocalHyperellipticCoordinates d c.val :=
              h₁.2.symm.trans h₂.2
            have hv := congrArg (reciprocalHyperellipticCoordinates d) hh
            rwa [reciprocalHyperellipticCoordinates_involutive d a.val h₁.1,
              reciprocalHyperellipticCoordinates_involutive d c.val h₂.1] at hv
          | inr c =>
            simp only [realHyperellipticChartRelation] at h₁ h₂ ⊢
            exact h₂ ▸ h₁
      | inr a =>
        cases b with
        | inl b =>
          cases c with
          | inl c =>
            simp only [realHyperellipticChartRelation] at h₁ h₂ ⊢
            exact h₂ ▸ h₁
          | inr c =>
            simp only [realHyperellipticChartRelation] at h₁ h₂ ⊢
            exact Subtype.ext (h₁.2.trans h₂.2.symm)
        | inr b =>
          cases c <;> simp only [realHyperellipticChartRelation] at h₁ h₂ ⊢ <;> exact h₁ ▸ h₂
  }

abbrev RealHyperellipticTwoChartSpace (p : ℝ[X]) :=
  Quotient (realHyperellipticChartSetoid p)

def realHyperellipticFiniteChart (p : ℝ[X]) :
    RealHyperellipticAffineChart p → RealHyperellipticTwoChartSpace p :=
  fun z => Quotient.mk _ (Sum.inl z)

def realHyperellipticReciprocalChart (p : ℝ[X]) :
    RealHyperellipticAffineChart (realHyperellipticInfinityPolynomial p) → RealHyperellipticTwoChartSpace p :=
  fun z => Quotient.mk _ (Sum.inr z)

theorem continuous_realHyperellipticFiniteChart (p : ℝ[X]) :
    Continuous (realHyperellipticFiniteChart p) :=
  continuous_quotient_mk'.comp continuous_inl

theorem continuous_realHyperellipticReciprocalChart (p : ℝ[X]) :
    Continuous (realHyperellipticReciprocalChart p) :=
  continuous_quotient_mk'.comp continuous_inr

private theorem isCompact_hyperellipticChart_strip (p : ℝ[X]) :
    IsCompact {z : RealHyperellipticAffineChart p | |z.val.1|≤1} := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  let M := Real.sqrt (max B 0)
  have hM : 0≤M := Real.sqrt_nonneg _
  have hC : IsClosed {z : ℝ×ℝ | z.2^2=p.eval z.1} :=
    isClosed_eq (continuous_snd.pow 2) (p.continuous.comp continuous_fst)
  have hE : {z : RealHyperellipticAffineChart p | |z.val.1|≤1} =
      (Subtype.val : RealHyperellipticAffineChart p → ℝ×ℝ) ⁻¹' (Icc (-1:ℝ) 1 ×ˢ Icc (-M) M) := by
    ext z
    change |z.val.1|≤1 ↔ z.val.1∈Icc (-1:ℝ) 1 ∧ z.val.2∈Icc (-M) M
    constructor
    · intro hz
      have hx := abs_le.mp hz
      have hh : z.val.2^2≤M^2 := by
        rw [show M^2=max B 0 from Real.sq_sqrt (le_max_right _ _),z.property]
        exact (le_abs_self _).trans (((Real.norm_eq_abs _) ▸ hB _ hx).trans (le_max_left _ _))
      exact ⟨hx,abs_le.mp (abs_le_of_sq_le_sq hh hM)⟩
    · exact fun h => abs_le.mpr h.1
  rw [hE]
  exact hC.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)

theorem compactSpace_realHyperellipticTwoChartSpace (p : ℝ[X]) :
    CompactSpace (RealHyperellipticTwoChartSpace p) := by
  let q := realHyperellipticInfinityPolynomial p
  let A := realHyperellipticFiniteChart p ''
    {z : RealHyperellipticAffineChart p | |z.val.1|≤1}
  let B := realHyperellipticReciprocalChart p ''
    {z : RealHyperellipticAffineChart q | |z.val.1|≤1}
  have hA : IsCompact A := (isCompact_hyperellipticChart_strip p).image
    (continuous_realHyperellipticFiniteChart p)
  have hB : IsCompact B := (isCompact_hyperellipticChart_strip q).image
    (continuous_realHyperellipticReciprocalChart p)
  have hInv {x : ℝ} (hx : 1 < |x|) : |x⁻¹|≤1 := by
    rw [abs_inv]
    exact (inv_le_one₀ (zero_lt_one.trans hx)).mpr hx.le
  have hUnion : A∪B=univ := by
    apply eq_univ_of_forall
    intro z
    refine Quotient.inductionOn z (fun s => ?_)
    rcases s with y | y
    · by_cases hy : |y.val.1|≤1
      · exact Or.inl ⟨y,hy,rfl⟩
      · have hy₀ : y.val.1≠0 := by intro h; simp [h] at hy
        let u : RealHyperellipticChartOverlap p := ⟨y.val,hy₀,y.property⟩
        let v := realHyperellipticChartOverlapHomeomorph p u
        let w : RealHyperellipticAffineChart q := ⟨v.val,v.property.2⟩
        have hw : |w.val.1|≤1 := hInv (lt_of_not_ge hy)
        have he : realHyperellipticFiniteChart p y=realHyperellipticReciprocalChart p w :=
          Quotient.sound ⟨hy₀,rfl⟩
        exact Or.inr ⟨w,hw,he.symm⟩
    · by_cases hy : |y.val.1|≤1
      · exact Or.inr ⟨y,hy,rfl⟩
      · have hy₀ : y.val.1≠0 := by intro h; simp [h] at hy
        let v : RealHyperellipticChartOverlap q := ⟨y.val,hy₀,y.property⟩
        let u := (realHyperellipticChartOverlapHomeomorph p).symm v
        let w : RealHyperellipticAffineChart p := ⟨u.val,u.property.2⟩
        have hw : |w.val.1|≤1 := hInv (lt_of_not_ge hy)
        have he : realHyperellipticFiniteChart p w=realHyperellipticReciprocalChart p y :=
          Quotient.sound ⟨u.property.1,(reciprocalHyperellipticCoordinates_involutive
            ((p.natDegree+1)/2) y.val hy₀).symm⟩
        exact Or.inl ⟨w,hw,he⟩
  exact ⟨hUnion ▸ hA.union hB⟩

theorem realHyperellipticFiniteChart_injective (p : ℝ[X]) :
    Function.Injective (realHyperellipticFiniteChart p) := by
  intro a b h
  exact Quotient.exact h

theorem realHyperellipticReciprocalChart_injective (p : ℝ[X]) :
    Function.Injective (realHyperellipticReciprocalChart p) := by
  intro a b h
  exact Quotient.exact h

theorem realHyperellipticReciprocalChart_mem_finite_iff
    (p : ℝ[X]) (z : RealHyperellipticAffineChart (realHyperellipticInfinityPolynomial p)) :
    realHyperellipticReciprocalChart p z∈range (realHyperellipticFiniteChart p) ↔ z.val.1≠0 := by
  constructor
  · rintro ⟨w,hw⟩
    have h : w.val.1≠0 ∧ z.val=reciprocalHyperellipticCoordinates ((p.natDegree+1)/2) w.val :=
      Quotient.exact hw
    rw [h.2]
    exact inv_ne_zero h.1
  · intro hz
    let v : RealHyperellipticChartOverlap (realHyperellipticInfinityPolynomial p) := ⟨z.val,hz,z.property⟩
    let u := (realHyperellipticChartOverlapHomeomorph p).symm v
    let w : RealHyperellipticAffineChart p := ⟨u.val,u.property.2⟩
    exact ⟨w,Quotient.sound ⟨u.property.1,
      (reciprocalHyperellipticCoordinates_involutive ((p.natDegree+1)/2) z.val hz).symm⟩⟩

theorem realHyperellipticTwoChartSpace_finite_chart_compl_ncard_le_two (p : ℝ[X]) :
    ((range (realHyperellipticFiniteChart p))ᶜ).ncard≤2 := by
  let q := realHyperellipticInfinityPolynomial p
  let F := {y : ℝ | y^2=q.eval 0}
  let A := (range (realHyperellipticFiniteChart p))ᶜ
  let φ (y : F) : A :=
    ⟨realHyperellipticReciprocalChart p ⟨(0,y.val),y.property⟩,
      fun h => (realHyperellipticReciprocalChart_mem_finite_iff p _).mp h rfl⟩
  have hinj : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    have he := realHyperellipticReciprocalChart_injective p (congrArg Subtype.val h)
    exact congrArg (fun z : RealHyperellipticAffineChart q => z.val.2) he
  have hsurj : Function.Surjective φ := by
    rintro ⟨z,hz⟩
    revert hz
    refine Quotient.inductionOn z (fun x => ?_)
    rcases x with y | y
    · exact fun hn => False.elim (hn ⟨y,rfl⟩)
    · intro hy
      have h₀ : y.val.1=0 :=
        not_ne_iff.mp (fun h => hy ((realHyperellipticReciprocalChart_mem_finite_iff p y).mpr h))
      have he : y.val.2^2=q.eval 0 := by rw [←h₀]; exact y.property
      refine ⟨⟨y.val.2,he⟩,Subtype.ext ?_⟩
      apply congrArg (realHyperellipticReciprocalChart p)
      exact Subtype.ext (Prod.ext h₀.symm rfl)
  have h := Set.ncard_congr' (Equiv.ofBijective φ ⟨hinj,hsurj⟩)
  rw [←h]
  exact realHyperellipticInfinity_fiber_ncard_le_two p

end KacLimitSet2611
