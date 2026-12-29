import KacFiniteMomentLimitSet.SignedWindowPrefixSubfamily
import KacFiniteMomentLimitSet.SignedWindowJetSupport
import KacFiniteMomentLimitSet.PrefixBlockUnionJointBound
import KacFiniteMomentLimitSet.FiniteLinearBlockEvents
import KacFiniteMomentLimitSet.LinearJetPrefixTailAlternative

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1800000 in
theorem measureReal_disjoint_window_full_linear_jets_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (U : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ) (hh : ∀ r, 0 < h r)
    (hU : (↑U : Set (Bool × ℕ)).Pairwise (fun r s => Disjoint
      (signedDyadicCoefficientWindow (1 / 64) 16 h r) (signedDyadicCoefficientWindow (1 / 64) 16 h s)))
    (d n : Bool × ℕ → ℕ) (N : ℕ) (b : ∀ r, Fin (d r) → ℕ → ℝ)
    (a : ∀ r, Fin (d r) → ℝ) (ε₀ ε₁ : Bool × ℕ → ℝ)
    {β A Λ : ℝ} (hβ : 0 < β) (hA : 0 ≤ A)
    (hε : ∀ r ∈ U, 0 ≤ ε₁ r) (hTol : ∀ r ∈ U, ε₀ r + (1 / 8) * ε₁ r ≤ ε₁ r)
    (hCut : ∀ r ∈ U, ⌈16 * (2 : ℝ) ^ r.2 * h r⌉₊ ≤ n r + 1)
    (hCover : ∀ r ∈ U, n r + 1 ≤ 2 ^ N)
    (hFresh : ∀ r ∈ U, ∀ z : Fin (d r) → ℝ,
      μ.real {ω | ∀ j, |linearCoefficientJet (b r)
        (Finset.Ico ⌈(1 / 64 : ℝ) * (2 : ℝ) ^ r.2 * h r⌉₊ ⌈16 * (2 : ℝ) ^ r.2 * h r⌉₊)
        (fun i => X i ω) j - z j| ≤ ε₁ r} ≤ Real.exp (-(2 * A * h r)))
    (hTail : ∀ (r : Bool × ℕ), r ∈ U → ∀ (j : Fin (d r)) (k : Fin N),
      μ.real {ω | geometricBlockWeight β r.2 k * ε₁ r ≤
        |linearCoefficientJet (b r)
          (Finset.Ico ⌈16 * (2 : ℝ) ^ r.2 * h r⌉₊ (n r + 1) ∩ physicalDyadicBlock k)
          (fun i => X i ω) j|} ≤
        Real.exp (-((2 * A) * ((h r + 1 + |(k.val : ℝ) - (r.2 : ℝ)|) /
          geometricBlockWeight β r.2 k))))
    (hWeight : ∀ r ∈ U, (∑ v : Option (Fin (d r) × Fin N),
      Real.exp (-(A * prefixBlockLabelCost (h r) r.2 v))) ≤ Real.exp (-(Λ * h r))) :
    μ.real (⋂ r ∈ U, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
      (Finset.range (n r + 1)) (fun i => X i ω) j - a r j| ≤ ε₀ r}) ≤
      Real.exp (-(Λ * ∑ r ∈ U, h r)) := by
  let D (r : U) (k : ℕ) := Finset.Ico ⌈16 * (2 : ℝ) ^ r.val.2 * h r⌉₊ (n r + 1) ∩ physicalDyadicBlock k
  let E (r : U) := {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
    (Finset.range ⌈16 * (2 : ℝ) ^ r.val.2 * h r⌉₊) (fun i => X i ω) j - a r j| ≤ ε₁ r}
  let C (r : U) (j : Fin (d r)) (k : ℕ) := finiteLinearBlockEvent (b r) (D r k)
    (physicalDyadicBlock k) j (geometricBlockWeight β r.val.2 k * ε₁ r)
  have hPre (r : U) (j : Fin (d r)) (k : ℕ) :
      (fun ω (i : physicalDyadicBlock k) => X i ω) ⁻¹' C r j k =
        {ω | geometricBlockWeight β r.val.2 k * ε₁ r ≤ |linearCoefficientJet (b r) (D r k) (fun i => X i ω) j|} :=
    finiteLinearBlockEvent_preimage X (b r) (D r k) (physicalDyadicBlock k) Finset.inter_subset_right j _
  have hPrefix (W : Finset U) : μ.real (⋂ r ∈ W, E r) ≤
      Real.exp (-(2 * A * ∑ r ∈ W, h r)) :=
    measureReal_signed_window_prefix_subfamily_le_exp hX hm U
      (by norm_num : (1 / 64 : ℝ) < 16) h hh hU d b a ε₁ hFresh W
  have hBound := prefix_block_union_joint_bound X hX hm U (fun r => h r) (fun r => d r) N
    hβ hA (fun r => (hh r).le) E hPrefix C
    (fun r j k => finiteLinearBlockEvent_measurable (b r) (D r k) (physicalDyadicBlock k) j _)
    (fun r j k => by rw [hPre]; exact hTail r r.property j k)
    (fun r => hWeight r r.property)
  have hSub : (⋂ r ∈ U, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
      (Finset.range (n r + 1)) (fun i => X i ω) j - a r j| ≤ ε₀ r}) ⊆
      ⋂ r : U, E r ∪ ⋃ v : Fin (d r) × Fin N,
        (fun ω (i : physicalDyadicBlock v.2) => X i ω) ⁻¹' C r v.1 v.2 := by
    intro ω hω
    apply Set.mem_iInter.mpr
    intro r
    have hFull := Set.mem_iInter.mp (Set.mem_iInter.mp hω r) r.property
    have hAlt := linear_jet_small_box_subset_prefix_or_upper_blocks X (b r) (a r) (n r)
      ⌈16 * (2 : ℝ) ^ r.val.2 * h r⌉₊ N r.val.2
      (fixed_dyadic_window_upper_positive (hh r) r.val.2) (hCut r r.property) (hCover r r.property)
      hβ (hε r r.property) (hTol r r.property) hFull
    rcases hAlt with hP | hT
    · exact Or.inl hP
    · apply Or.inr
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hT
      apply Set.mem_iUnion.mpr
      refine ⟨v, ?_⟩
      rw [hPre]
      exact hv
  refine (measureReal_mono hSub).trans (hBound.trans_eq ?_)
  rw [Finset.sum_coe_sort U h]

end KacFiniteMomentLimitSet
