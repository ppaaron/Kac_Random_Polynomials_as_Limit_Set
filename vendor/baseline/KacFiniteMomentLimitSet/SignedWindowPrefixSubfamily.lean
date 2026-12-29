import KacFiniteMomentLimitSet.SignedWindowPrefixProduct

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem measureReal_signed_window_prefix_subfamily_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (U : Finset (Bool × ℕ)) {A B L : ℝ} (hab : A < B)
    (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r)
    (hU : (↑U : Set (Bool × ℕ)).Pairwise (fun r s => Disjoint
      (signedDyadicCoefficientWindow A B w r) (signedDyadicCoefficientWindow A B w s)))
    (d : Bool × ℕ → ℕ) (b : ∀ r, Fin (d r) → ℕ → ℝ) (a : ∀ r, Fin (d r) → ℝ)
    (ε : Bool × ℕ → ℝ)
    (hTail : ∀ r ∈ U, ∀ z : Fin (d r) → ℝ,
      μ.real {ω | ∀ j, |linearCoefficientJet (b r)
        (Finset.Ico ⌈A * (2 : ℝ) ^ r.2 * w r⌉₊ ⌈B * (2 : ℝ) ^ r.2 * w r⌉₊)
        (fun i => ξ i ω) j - z j| ≤ ε r} ≤ Real.exp (-(L * w r)))
    (W : Finset U) :
    μ.real (⋂ r ∈ W, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
      (Finset.range ⌈B * (2 : ℝ) ^ r.val.2 * w r⌉₊) (fun i => ξ i ω) j - a r j| ≤ ε r}) ≤
      Real.exp (-(L * ∑ r ∈ W, w r)) := by
  classical
  let emb : U ↪ Bool × ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let V := W.map emb
  have hVU : V ⊆ U := by
    intro r hr
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hr
    exact s.property
  have hV : (↑V : Set (Bool × ℕ)).Pairwise (fun r s => Disjoint
      (signedDyadicCoefficientWindow A B w r) (signedDyadicCoefficientWindow A B w s)) := by
    intro r hr s hs hne
    exact hU (hVU hr) (hVU hs) hne
  have hBound := measureReal_signed_disjoint_window_prefix_jets_le_product hξ hm V hab w hw hV
    d b a ε (fun r => Real.exp (-(L * w r))) (fun r => (Real.exp_pos _).le)
    (fun r hr => hTail r (hVU hr))
  have hEvent : (⋂ r ∈ W, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
      (Finset.range ⌈B * (2 : ℝ) ^ r.val.2 * w r⌉₊) (fun i => ξ i ω) j - a r j| ≤ ε r}) =
      (⋂ r ∈ V, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
      (Finset.range ⌈B * (2 : ℝ) ^ r.2 * w r⌉₊) (fun i => ξ i ω) j - a r j| ≤ ε r}) := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro h r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hr
      exact h s hs
    · intro h r hr
      exact h r (Finset.mem_map.mpr ⟨r, hr, rfl⟩)
  rw [hEvent]
  refine hBound.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 2
  exact Finset.sum_map W emb w

end KacFiniteMomentLimitSet
