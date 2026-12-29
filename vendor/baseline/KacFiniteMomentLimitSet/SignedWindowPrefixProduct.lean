import KacFiniteMomentLimitSet.SignedDyadicWindowSelection
import KacFiniteMomentLimitSet.LinearJetPrefixProduct

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem measureReal_signed_disjoint_window_prefix_jets_le_product
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (U : Finset (Bool × ℕ)) {A B : ℝ} (hab : A < B)
    (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r)
    (hU : (↑U : Set (Bool × ℕ)).Pairwise (fun r s => Disjoint
      (signedDyadicCoefficientWindow A B w r) (signedDyadicCoefficientWindow A B w s)))
    (d : Bool × ℕ → ℕ) (b : ∀ r, Fin (d r) → ℕ → ℝ) (a : ∀ r, Fin (d r) → ℝ)
    (ε C : Bool × ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hTail : ∀ r ∈ U, ∀ z : Fin (d r) → ℝ,
      μ.real {ω | ∀ j, |linearCoefficientJet (b r)
        (Finset.Ico ⌈A * (2 : ℝ) ^ r.2 * w r⌉₊ ⌈B * (2 : ℝ) ^ r.2 * w r⌉₊)
        (fun i => ξ i ω) j - z j| ≤ ε r} ≤ C r) :
    μ.real (⋂ r ∈ U, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
      (Finset.range ⌈B * (2 : ℝ) ^ r.2 * w r⌉₊) (fun i => ξ i ω) j - a r j| ≤ ε r}) ≤
      ∏ r ∈ U, C r := by
  classical
  let l (r : Bool × ℕ) := A * (2 : ℝ) ^ r.2 * w r
  let I := (↑U : Set (Bool × ℕ))
  let low (r : I) := l r
  have hInj : Function.Injective low := by
    intro r s he
    by_contra! hs
    have hn : (r : Bool × ℕ) ≠ (s : Bool × ℕ) := fun h => hs (Subtype.ext h)
    have hd := hU r.property s.property hn
    have hrM := signedDyadicCoefficientWindow_lower_mem hab w hw r
    have hsM := signedDyadicCoefficientWindow_lower_mem hab w hw s
    change l r = l s at he
    change l s ∈ signedDyadicCoefficientWindow A B w s at hsM
    rw [← he] at hsM
    exact Set.disjoint_left.mp hd hrM hsM
  let lin : LinearOrder I := LinearOrder.lift' low hInj
  let lo (r : I) := ⌈A * (2 : ℝ) ^ r.val.2 * w r⌉₊
  let hi (r : I) := ⌈B * (2 : ℝ) ^ r.val.2 * w r⌉₊
  have hLo (r : I) (_ : r ∈ (Finset.univ : Finset I)) : lo r ≤ hi r := by
    apply Nat.ceil_mono
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hab (by positivity)) (hw r)).le
  have hOrd (r : I) (_ : r ∈ (Finset.univ : Finset I)) (s : I)
      (_ : s ∈ (Finset.univ : Finset I)) (hrs : low r < low s) : hi r ≤ lo s := by
    have hn : (r : Bool × ℕ) ≠ (s : Bool × ℕ) := fun h => hrs.ne (congrArg l h)
    apply Nat.ceil_mono
    exact signedDyadicCoefficientWindow_disjoint_order hab w hw r s
      (hU r.property s.property hn) hrs.le
  have hh := @measureReal_iInter_prefix_linearJets_le_prod Ω I lin _ μ _ ξ hξ hm
    Finset.univ lo hi hLo hOrd (fun r : I => d r) (fun r => b r) (fun r => a r)
    (fun r => ε r) (fun r => C r) (fun r => hC r) (fun r _ => hTail r r.property)
  let E (r : Bool × ℕ) := {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
    (Finset.range ⌈B * (2 : ℝ) ^ r.2 * w r⌉₊) (fun i => ξ i ω) j - a r j| ≤ ε r}
  change μ.real (⋂ r : I, ⋂ _ : r ∈ (Finset.univ : Finset I), E r) ≤ ∏ r : I, C r at hh
  have he : (⋂ r : I, ⋂ _ : r ∈ (Finset.univ : Finset I), E r) = (⋂ r ∈ U, E r) := by
    ext ω
    simp only [Set.mem_iInter]
    exact ⟨fun h r hr => h ⟨r, hr⟩ (Finset.mem_univ _), fun h r _ => h r r.property⟩
  rw [he] at hh
  exact hh.trans_eq (Finset.prod_coe_sort U C)

end KacFiniteMomentLimitSet
