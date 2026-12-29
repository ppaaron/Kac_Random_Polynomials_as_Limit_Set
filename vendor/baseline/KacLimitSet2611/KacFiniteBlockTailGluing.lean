import KacLimitSet2611.KacCouplingBlockLaw

/-! Translate each finite block tail to the countable product and apply
Borel–Cantelli before accumulating the ordinary prefix errors. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

noncomputable def kacFiniteCouplingPrefix {d : ℕ} (X G : Fin d → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < m), (X j-G j)

def kacFiniteCouplingBad {Ω : Type*} {d : ℕ} (X G : Ω → Fin d → ℝ) (u : ℝ) :
    Set Ω :=
  ⋃ m : Fin (d+1), {ω | u < |kacFiniteCouplingPrefix (X ω) (G ω) m.val|}

theorem measurableSet_kacFiniteCouplingBad {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X G : Ω → Fin d → ℝ} (hX : Measurable X) (hG : Measurable G) (u : ℝ) :
    MeasurableSet (kacFiniteCouplingBad X G u) := by
  refine MeasurableSet.iUnion (fun m => measurableSet_lt measurable_const ?_)
  apply Measurable.abs
  unfold kacFiniteCouplingPrefix
  exact Finset.measurable_sum _ (fun j _ =>
    ((measurable_pi_apply j).comp hX).sub ((measurable_pi_apply j).comp hG))

theorem kacSignedPrefixDifference_concat_sub_eq_finite
    (X G : ∀ k : ℕ, Fin (kacCouplingBlockLength k) → ℝ)
    (k m : ℕ) (hm : m ≤ kacCouplingBlockLength k) :
    kacSignedPrefixDifference (concatenateKacCouplingBlocks X) (concatenateKacCouplingBlocks G) 1
        (kacCouplingBlockStart k+m) -
      kacSignedPrefixDifference (concatenateKacCouplingBlocks X) (concatenateKacCouplingBlocks G) 1
        (kacCouplingBlockStart k) =
        kacFiniteCouplingPrefix (X k) (G k) m := by
  let S := Finset.univ.filter (fun j : Fin (kacCouplingBlockLength k) => j.val < m)
  have hS : S.map Fin.valEmbedding=Finset.range m := by
    ext j
    constructor
    · intro hj
      obtain ⟨v,hv,hj⟩ := Finset.mem_map.mp hj
      exact Finset.mem_range.mpr (hj ▸ (Finset.mem_filter.mp hv).2)
    · intro hj
      have h := Finset.mem_range.mp hj
      exact Finset.mem_map.mpr ⟨⟨j,h.trans_le hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  simp only [kacSignedPrefixDifference,one_pow,one_mul,Finset.sum_range_add,add_sub_cancel_left]
  change (∑ j ∈ Finset.range m,
    (concatenateKacCouplingBlocks X (kacCouplingBlockStart k+j)-
      concatenateKacCouplingBlocks G (kacCouplingBlockStart k+j))) = ∑ j ∈ S, (X k j-G k j)
  rw [←hS,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.valEmbedding_apply,concatenateKacCouplingBlocks_apply]

theorem ae_logarithmicKacOrdinaryPrefixApproximation_of_finite_block_tails
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (X G : ∀ k, Ω k → Fin (kacCouplingBlockLength k) → ℝ)
    (hX : ∀ k, Measurable (X k)) (hG : ∀ k, Measurable (G k))
    {A C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (htail : ∀ k x, 0 ≤ x →
      (P k).real (kacFiniteCouplingBad (X k) (G k)
        (C*Real.log ((kacCouplingBlockLength k:ℝ)+1)+x)) ≤ A*Real.exp (-c*x)) :
    ∀ᵐ ω ∂Measure.infinitePi P, LogarithmicKacOrdinaryPrefixApproximation
      (concatenateKacCouplingBlocks (fun k => X k (ω k)))
      (concatenateKacCouplingBlocks (fun k => G k (ω k))) := by
  let μ := Measure.infinitePi P
  let F (k : ℕ) := kacFiniteCouplingBad (X k) (G k)
    (C*Real.log ((kacCouplingBlockLength k:ℝ)+1)+(k:ℝ))
  let E (k : ℕ) := (fun ω : ∀ j, Ω j => ω k) ⁻¹' F k
  have hsum : Summable (fun k => μ.real (E k)) := by
    have hs := (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left A
    apply hs.of_norm_bounded_eventually_nat
    refine Eventually.of_forall (fun k => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    change μ.real ((fun ω : ∀ j, Ω j => ω k) ⁻¹' F k) ≤ _
    rw [(measurePreserving_evaluate_coupling_block P k).measureReal_preimage
      (measurableSet_kacFiniteCouplingBad (hX k) (hG k) _).nullMeasurableSet,←Real.exp_nat_mul]
    have h := htail k (k:ℝ) (Nat.cast_nonneg _)
    rw [show ((k:ℝ)*(-c))= -c*(k:ℝ) by ring]
    exact h
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum] with ω hω
  let U (k : ℕ) := X k (ω k)
  let V (k : ℕ) := G k (ω k)
  let S := kacSignedPrefixDifference (concatenateKacCouplingBlocks U) (concatenateKacCouplingBlocks V) 1
  let D := 2*C*Real.log 2+1
  have hD : 0 ≤ D := add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) zero_le_one
  have h₀ : S 0=0 := by simp [S,kacSignedPrefixDifference]
  apply logarithmic_prefix_bound_of_coupling_blocks h₀ hD
  filter_upwards [hω] with k hk n hn
  let B := kacCouplingBlockStart k
  let m := n-B
  have hkm : B+m=n := Nat.add_sub_of_le hn.1
  have hm : m≤kacCouplingBlockLength k := Nat.sub_le_sub_right hn.2 B
  have hbound : |kacFiniteCouplingPrefix (U k) (V k) m| ≤
      C*Real.log ((kacCouplingBlockLength k:ℝ)+1)+(k:ℝ) := by
    apply le_of_not_gt
    intro h
    exact hk (mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_of_le hm⟩,h⟩)
  have hlog := mul_le_mul_of_nonneg_left (log_kacCouplingBlockLength_add_one_le k) hC
  have hk₂ : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have he : S n-S B=kacFiniteCouplingPrefix (U k) (V k) m := by
    rw [←hkm]
    exact kacSignedPrefixDifference_concat_sub_eq_finite U V k m hm
  change |S n-S B| ≤ D*(2:ℝ)^k
  rw [he]
  refine hbound.trans ?_
  unfold D
  rw [pow_succ] at hlog
  nlinarith only [hlog,hk₂]

end KacLimitSet2611
