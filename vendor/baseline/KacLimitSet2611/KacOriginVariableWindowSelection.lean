import KacLimitSet2611.WeightedDisjointVariableCharge
import KacLimitSet2611.KacGeometricBoundedOverlapCharge

/-! The right side of a coefficient window may be extended by the band
index. Discarded height is still charged to a bounded neighborhood. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def originCoefficientWindow (a b g : ℝ) (r : ℕ) (h : ℝ) : Set ℝ :=
  Ico (a*g^r*h) (b*g^r*(h+r+1))

theorem exists_originCoefficientWindow_selection
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r,0 < w r)
    {a b g : ℝ} (ha : 0 < a) (hab : a < b) (hg : 1 < g)
    (J : ℕ → ℕ) (hJ : ∀ r∈S, b*(w r+(r:ℝ)+1)≤a*g^(J r)*w r) :
    ∃ U⊆S, (↑U : Set ℕ).Pairwise
      (fun r s => Disjoint (originCoefficientWindow a b g r (w r))
        (originCoefficientWindow a b g s (w s))) ∧
      (∑ r∈S,w r)≤∑ r∈U,((2*(J r:ℝ)+1)+(1-g⁻¹)⁻¹)*w r := by
  classical
  let bad r s := ¬Disjoint (originCoefficientWindow a b g r (w r))
    (originCoefficientWindow a b g s (w s))
  let cost r := ((2*(J r:ℝ)+1)+(1-g⁻¹)⁻¹)*w r
  have hb : 0 < b := ha.trans hab
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hbRefl (r : ℕ) : bad r r := by
    apply Set.not_disjoint_iff.mpr
    have h : a*g^r*w r < b*g^r*(w r+(r:ℝ)+1) := by
      have h₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hab (pow_pos hg₀ r)) (hw r)
      have h₂ : w r ≤ w r+(r:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) r]
      exact h₁.trans_le (mul_le_mul_of_nonneg_left h₂ (by positivity))
    exact ⟨_,⟨le_rfl,h⟩,⟨le_rfl,h⟩⟩
  have hbSymm : Symmetric bad := by
    intro i j hij hji
    exact hij hji.symm
  have hcost (r : ℕ) (hr : r∈S) :
      (∑ s ∈ S.filter (fun s => bad r s ∧ w s≤w r),w s)≤cost r := by
    let B := b*(w r+(r:ℝ)+1)/w r
    have hB : B≤a*g^(J r) := (div_le_iff₀ (hw r)).mpr (hJ r hr)
    have hBw : B*w r=b*(w r+(r:ℝ)+1) := div_mul_cancel₀ _ (hw r).ne'
    apply sum_le_geometric_bounded_overlap_charge _ w hw ha hg (J r) hB r
    · intro s hs
      exact (Finset.mem_filter.mp hs).2.2
    · intro s hs hsr
      obtain ⟨z,h₀,h₁⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp hs).2.1
      have hsmall : w s+(s:ℝ)+1≤w r+(r:ℝ)+1 := by
        have h := (Finset.mem_filter.mp hs).2.2
        have hs' : (s:ℝ)≤(r:ℝ) := Nat.cast_le.mpr hsr
        linarith only [h,hs']
      have H := h₀.1.trans_lt h₁.2
      change a*g^r*w r < b*g^s*(w s+(s:ℝ)+1) at H
      calc
        _ < _ := H
        _ ≤ b*g^s*(w r+(r:ℝ)+1) := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := by rw [show B*g^s*w r=g^s*(B*w r) by ring,hBw]; ring
    · intro s hs
      obtain ⟨z,h₀,h₁⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp hs).2.1
      have H := h₁.1.trans_lt h₀.2
      change a*g^s*w s < b*g^r*(w r+(r:ℝ)+1) at H
      exact H.trans_eq (by rw [show B*g^r*w r=g^r*(B*w r) by ring,hBw]; ring)
  obtain ⟨U,hU,hPair,hMass⟩ := exists_pairwise_selected_with_total_charge S bad hbRefl hbSymm
    w cost (fun r => (hw r).le) hcost
  refine ⟨U,hU,?_,hMass⟩
  intro r hr s hs hrs
  exact not_not.mp (hPair hr hs hrs)

end KacLimitSet2611

