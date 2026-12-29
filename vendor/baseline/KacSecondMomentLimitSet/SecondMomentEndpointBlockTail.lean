import KacSecondMomentLimitSet.SecondMomentEndpointStripTail
import KacSecondMomentLimitSet.SecondMomentEndpointPrefix
import KacFiniteMomentLimitSet.SignedRowProbability

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

def endpointBlockRootEvent (b S h : ℕ) : Set (ℕ → ℝ) :=
  {sample | ∃ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∃ reverse σ : Bool,
    (S + 1) * h ≤ realRootCount
      (kacPolynomial (fun j => (rowSign σ) ^ j * endpointCoefficientRow reverse n sample j) n)
      (Icc (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1)}

set_option maxHeartbeats 5000000 in
theorem second_moment_all_degree_endpoint_block_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ r p : ℝ, 0 < r ∧ 0 < p ∧ p < 1 ∧
      ∀ (b S d h : ℕ), S ≤ b → 2 ≤ d → 4 * d ≤ 2 ^ (b - S) → ∀ H > 0,
        (iidCoefficientMeasure ν).real (endpointBlockRootEvent b S h) ≤
          4 * (2 : ℝ) ^ b / H ^ 2 +
            4 * (2 : ℝ) ^ b * endpointStripOnPrefixBound r p b S d h (2 * H) := by
  classical
  obtain ⟨r, p, hr, hp, hpOne, hStrip⟩ := second_moment_endpoint_strip_on_prefix_tail hM hMean hSecond
  refine ⟨r, p, hr, hp, hpOne, ?_⟩
  intro b S d h hSb hd hMin H hH
  let P := iidCoefficientMeasure ν
  let I := Finset.Ico (2 ^ b) (2 * 2 ^ b)
  let Bound := endpointStripOnPrefixBound r p b S d h (2 * H)
  have hMpos : 0 < 2 * 2 ^ b := by positivity
  obtain ⟨E, hE, hPE, hPrefix⟩ := second_moment_endpoint_prefix_good hM hMean hSecond rowSign rowSign_abs hMpos hH
  let F (i : I × Bool × Bool) : Set (ℕ → ℝ) :=
    endpointCoefficientRow i.2.1 i.1.val ⁻¹'
      endpointPrefixRootEvent (fun j => (rowSign i.2.2) ^ j) i.1.val ((S + 1) * h)
        (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1 (2 * H)
  have hEach (i : I × Bool × Bool) : P.real (F i) ≤ Bound := by
    have hN := Finset.mem_Ico.mp i.1.property
    have hUpper : (i.1.val : ℝ) ≤ 2 * (2 : ℝ) ^ b := by exact_mod_cast hN.2.le
    have hPhase (j : ℕ) : |(rowSign i.2.2) ^ j| = 1 := by rw [abs_pow, rowSign_abs, one_pow]
    have hRaw := hStrip b S d i.1.val h hSb hd hMin (hN.1.trans (Nat.le_succ _)) hUpper
      (fun j => (rowSign i.2.2) ^ j) hPhase (2 * H) (by positivity)
    exact (measureReal_preimage_le_of_preserving (endpointCoefficientRow_preserving i.2.1 i.1.val) _).trans hRaw
  have hUnion : P.real (⋃ i : I × Bool × Bool, F i) ≤ 4 * (2 : ℝ) ^ b * Bound := by
    calc
      _ ≤ ∑ i : I × Bool × Bool, P.real (F i) := measureReal_iUnion_fintype_le F
      _ ≤ ∑ _i : I × Bool × Bool, Bound := sum_le_sum (fun i _ => hEach i)
      _ = _ := by
        have hCard : I.card = 2 ^ b := by dsimp only [I]; rw [Nat.card_Ico]; omega
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
          hCard, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        ring
  have hSub : endpointBlockRootEvent b S h ⊆ E ∪ ⋃ i : I × Bool × Bool, F i := by
    intro sample hSample
    by_cases hs : sample ∈ E
    · exact Or.inl hs
    obtain ⟨n, hn, reverse, σ, hCount⟩ := hSample
    have hN : n + 1 ≤ 2 * 2 ^ b := (Finset.mem_Ico.mp hn).2
    have hGood := hPrefix sample hs n hN reverse σ
    refine Or.inr (Set.mem_iUnion.mpr ⟨(⟨n, hn⟩, reverse, σ), ?_⟩)
    exact ⟨hGood, hCount⟩
  have hPE' : P.real E ≤ 4 * (2 : ℝ) ^ b / H ^ 2 := by
    convert hPE using 1 <;> push_cast <;> ring
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add hPE' hUnion))

end KacSecondMomentLimitSet
