import KacSecondMomentLimitSet.SecondMomentEndpointRootTail
import KacSecondMomentLimitSet.EndpointDyadicCover

set_option autoImplicit false

open Polynomial MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def endpointStripOnPrefixBound (r p : ℝ) (b S d h : ℕ) (H : ℝ) : ℝ :=
  endpointEvaluationSmallBoxBound r p d (2 ^ b) ((6 * Real.exp 1 * H) * (2 / 3 : ℝ) ^ h) +
    ∑ s ∈ range S, endpointEvaluationSmallBoxBound r p d (2 ^ (b - s)) ((8 * H) * (2 / 3 : ℝ) ^ h)

set_option maxHeartbeats 5000000 in
theorem second_moment_endpoint_strip_on_prefix_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ r p : ℝ, 0 < r ∧ 0 < p ∧ p < 1 ∧
      ∀ (b S d n h : ℕ), S ≤ b → 2 ≤ d → 4 * d ≤ 2 ^ (b - S) →
        2 ^ b ≤ n + 1 → (n : ℝ) ≤ 2 * (2 : ℝ) ^ b →
        ∀ α : ℕ → ℝ, (∀ j, |α j| = 1) → ∀ H > 0,
          (iidCoefficientMeasure ν).real
            (endpointPrefixRootEvent α n ((S + 1) * h) (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1 H) ≤
              endpointStripOnPrefixBound r p b S d h H := by
  classical
  obtain ⟨r, p, hr, hp, hpOne, hTail⟩ := second_moment_endpoint_prefix_root_tail hM hMean hSecond
  refine ⟨r, p, hr, hp, hpOne, ?_⟩
  intro b S d n h hSb hd hMin hnLower hnUpper α hα H hH
  have hScale (s : ℕ) (hs : s ≤ S) : 4 * d ≤ 2 ^ (b - s) ∧ 2 ^ (b - s) ≤ n + 1 := by
    have hExp : b - S ≤ b - s := by omega
    have hLow := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hExp
    have hHigh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.sub_le b s)
    exact ⟨hMin.trans hLow, hHigh.trans hnLower⟩
  have hFullScale : 4 * d ≤ 2 ^ b := (hScale 0 (Nat.zero_le S)).1
  let Eterm := endpointPrefixRootEvent α n h (1 - 1 / (2 : ℝ) ^ b) 1 H
  let Eord (s : Fin S) := endpointPrefixRootEvent α n h
    (1 - 2 / (2 : ℝ) ^ (b - s.val)) (1 - 1 / (2 : ℝ) ^ (b - s.val)) H
  have hTerm : (iidCoefficientMeasure ν).real Eterm ≤
      endpointEvaluationSmallBoxBound r p d (2 ^ b) ((6 * Real.exp 1 * H) * (2 / 3 : ℝ) ^ h) := by
    have hh := (hTail d (2 ^ b) n h hd hFullScale hnLower α hα H hH).2
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnUpper)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hOrd (s : Fin S) : (iidCoefficientMeasure ν).real (Eord s) ≤
      endpointEvaluationSmallBoxBound r p d (2 ^ (b - s.val)) ((8 * H) * (2 / 3 : ℝ) ^ h) := by
    have hData := hScale s.val s.isLt.le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (hTail d (2 ^ (b - s.val)) n h hd hData.1 hData.2 α hα H hH).1
  have hSub : endpointPrefixRootEvent α n ((S + 1) * h) (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1 H ⊆
      Eterm ∪ ⋃ s : Fin S, Eord s := by
    intro sample hSample
    let P := kacPolynomial (fun j => α j * sample j) n
    have hPref : ∀ k ≤ n + 1, |∑ j ∈ range k, α j * sample j| ≤ H := hSample.1
    have hCount : (S + 1) * h ≤ realRootCount P (Icc (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1) := hSample.2
    by_cases hTermRoot : h ≤ realRootCount P (Icc (1 - 1 / (2 : ℝ) ^ b) 1)
    · exact Or.inl ⟨hPref, hTermRoot⟩
    by_cases hSome : ∃ s : Fin S, h ≤ realRootCount P
        (Icc (1 - 2 / (2 : ℝ) ^ (b - s.val)) (1 - 1 / (2 : ℝ) ^ (b - s.val)))
    · obtain ⟨s, hs⟩ := hSome
      exact Or.inr (Set.mem_iUnion.mpr ⟨s, hPref, hs⟩)
    have hTermSmall : realRootCount P (Icc (1 - 1 / (2 : ℝ) ^ b) 1) ≤ h - 1 := by omega
    have hSmall (s : ℕ) (hs : s ∈ range S) :
        realRootCount P (Icc (1 - 2 / (2 : ℝ) ^ (b - s)) (1 - 1 / (2 : ℝ) ^ (b - s))) ≤ h - 1 := by
      have hh := not_exists.mp hSome ⟨s, Finset.mem_range.mp hs⟩
      change ¬ h ≤ realRootCount P (Icc (1 - 2 / (2 : ℝ) ^ (b - s)) (1 - 1 / (2 : ℝ) ^ (b - s))) at hh
      omega
    have hSum : (∑ s ∈ range S, realRootCount P
        (Icc (1 - 2 / (2 : ℝ) ^ (b - s)) (1 - 1 / (2 : ℝ) ^ (b - s)))) ≤ S * (h - 1) :=
      (sum_le_sum hSmall).trans_eq (by simp)
    have hCover := endpoint_dyadic_scale_root_cover P b S hSb
    have hPos : 1 ≤ h := by omega
    have hPred : (h - 1) + 1 = h := Nat.sub_add_cancel hPos
    exfalso
    nlinarith only [hCover, hCount, hTermSmall, hSum, hPred]
  apply (measureReal_mono hSub).trans
  have hUnion := (measureReal_union_le Eterm (⋃ s : Fin S, Eord s)).trans
    (add_le_add hTerm ((measureReal_iUnion_fintype_le Eord).trans (sum_le_sum (fun s _ => hOrd s))))
  have hSumEq : (∑ s : Fin S, endpointEvaluationSmallBoxBound r p d (2 ^ (b - s.val)) ((8 * H) * (2 / 3 : ℝ) ^ h)) =
      ∑ s ∈ range S, endpointEvaluationSmallBoxBound r p d (2 ^ (b - s)) ((8 * H) * (2 / 3 : ℝ) ^ h) :=
    Fin.sum_univ_eq_sum_range (fun s : ℕ => endpointEvaluationSmallBoxBound r p d (2 ^ (b - s)) ((8 * H) * (2 / 3 : ℝ) ^ h)) S
  rw [hSumEq] at hUnion
  exact hUnion

end KacSecondMomentLimitSet
