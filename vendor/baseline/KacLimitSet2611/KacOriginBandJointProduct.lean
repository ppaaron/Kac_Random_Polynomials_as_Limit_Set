import KacLimitSet2611.KacOriginCoefficientBandGeometry
import KacLimitSet2611.KacDisjointPrefixJetProduct

/-! Reorder the selected windows by their real lower endpoints and
apply the product bound to their rounded coefficient blocks. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_disjoint_originBand_jets_le_product
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    (U : Finset ℕ) {a g : ℝ} (ha : 0 < a) (ha₁ : a < 16) (hg : 0 < g)
    (w : ℕ → ℝ) (hw : ∀ r,0 < w r)
    (hU : (↑U : Set ℕ).Pairwise (fun r s => Disjoint
      (originCoefficientWindow a 16 g r (w r)) (originCoefficientWindow a 16 g s (w s))))
    (F : ℕ → Finset ℕ) (q d : ℕ → ℕ) (ε C : ℕ → ℝ) (hC : ∀ r,0≤C r)
    (hTail : ∀ r∈U, ∀ z : Fin (d r) → ℝ,
      μ.real {ω | ∀ j, |kacNormalizedLogJet (originBandParameter g r) (q r) (F r)
        (Finset.Ico (originBandLowerIndex a g r (w r)) (originBandUpperIndex g r (w r)))
        (fun i => ξ i ω) j-z j|≤ε r} ≤ C r) :
    μ.real (⋂ r∈U,{ω | ∀ j : Fin (d r), |kacNormalizedLogJet (originBandParameter g r) (q r) (F r)
      (Finset.range (originBandUpperIndex g r (w r))) (fun i => ξ i ω) j|≤ε r}) ≤
    ∏ r∈U,C r := by
  classical
  let l (r : ℕ) := a*g^r*w r
  let I := (↑U : Set ℕ)
  let low (r : I) := l r
  have hInj : Function.Injective low := by
    intro r s he
    by_contra! hs
    have hn : (r:ℕ)≠(s:ℕ) := fun h => hs (Subtype.ext h)
    have hd : Disjoint (originCoefficientWindow a 16 g r (w r))
        (originCoefficientWindow a 16 g s (w s)) := hU r.property s.property hn
    rw [Set.disjoint_left] at hd
    have hrM := originCoefficientWindow_lower_mem ha ha₁ hg (hw r) r.val
    have hsM := originCoefficientWindow_lower_mem ha ha₁ hg (hw s) s.val
    change l r=l s at he
    change l s∈originCoefficientWindow a 16 g s (w s) at hsM
    rw [←he] at hsM
    exact hd hrM hsM
  let lin : LinearOrder I := LinearOrder.lift' low hInj
  let lo (r : I) := originBandLowerIndex a g r (w r)
  let hi (r : I) := originBandUpperIndex g r (w r)
  have hLo (r : I) (_ : r∈(Finset.univ : Finset I)) : lo r ≤ hi r :=
    originBand_lower_le_upper ha₁ hg (hw r) r.val
  have hOrd (r : I) (_ : r∈(Finset.univ : Finset I)) (s : I)
      (_ : s∈(Finset.univ : Finset I)) (hrs : low r < low s) : hi r ≤ lo s := by
    have hn : (r:ℕ)≠(s:ℕ) := fun h => hrs.ne (congrArg l h)
    have h₁ := originCoefficientWindow_disjoint_order ha ha₁ hg (hw r) (hw s)
      (hU r.property s.property hn) hrs.le
    exact Nat.ceil_mono h₁
  have hh := @measureReal_iInter_prefix_jets_le_prod Ω I lin _ μ _ ξ hξ hm Finset.univ lo hi hLo hOrd
    (fun r : I => F r) (fun r => d r) (fun r => q r) (fun r => originBandParameter g r)
    (fun r => ε r) (fun r => C r) (fun r => hC r) (fun r _ => hTail r r.property)
  let E (r : ℕ) := {ω | ∀ j : Fin (d r), |kacNormalizedLogJet (originBandParameter g r) (q r) (F r)
    (Finset.range (originBandUpperIndex g r (w r))) (fun i => ξ i ω) j|≤ε r}
  change μ.real (⋂ r : I,⋂ _ : r∈(Finset.univ : Finset I),E r)≤∏ r : I,C r at hh
  have he : (⋂ r : I,⋂ _ : r∈(Finset.univ : Finset I),E r)=(⋂ r∈U,E r) := by
    ext ω
    simp only [Set.mem_iInter]
    exact ⟨fun h r hr => h ⟨r,hr⟩ (Finset.mem_univ _),fun h r _ => h r r.property⟩
  rw [he] at hh
  change μ.real (⋂ r∈U,E r)≤_
  exact hh.trans_eq (Finset.prod_coe_sort U C)

end KacLimitSet2611

