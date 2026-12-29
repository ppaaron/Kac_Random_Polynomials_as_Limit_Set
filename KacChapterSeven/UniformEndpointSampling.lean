import KacSecondMomentLimitSet.SecondMomentEndpointStripTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from the six endpoint estimates of KacSecondMomentLimitSet.
The nonconcentration parameters are fixed before the choice of law. -/
open Polynomial Finset Matrix KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet
open scoped BigOperators Matrix

set_option maxHeartbeats 5000000 in
theorem uniform_endpoint_evaluation_small_box
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p < 1)
    (hGap : ∀ z : ℝ, ν.real (Set.Icc (z-r) (z+r)) ≤ 1-p) :
      ∀ (d m n : ℕ), 2 ≤ d → 4 * d ≤ m → m ≤ n + 1 →
        ∀ a : ℝ, 0 ≤ a → a ≤ 7 / 5 → ∀ α : ℕ → ℝ, (∀ j, |α j| = 1) →
          ∀ ε > 0, ∀ center : Fin d → ℝ,
            (iidCoefficientMeasure ν).real {sample | ∀ i : Fin d,
              |kacEval (fun j => α j * sample j) n
                (endpointPowerNode (m : ℝ) (endpointAnchorOffset d a) i) - center i| ≤ ε} ≤
              Real.exp (1 / 2) *
                ((20 / (1 - Real.exp (-(1 / 4 : ℝ)))) *
                  (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) /
                    Real.sqrt (((m / (2 * d) : ℕ) : ℝ) * p)) ^ d := by
  classical
  intro d m n hd hm hn a ha haUpper α hα ε hε center
  let P := iidCoefficientMeasure ν
  let Y (j : ℕ) (sample : ℕ → ℝ) := α j * sample j
  let b := m / (2 * d)
  let q := 2 * b
  let c := endpointAnchorOffset d a
  let x := endpointPowerNode (m : ℝ) c
  let v : Fin (2 * b) × Fin d → ℕ := endpointBlockIndex
  let B (i : Fin d) (j : ℕ) := x i ^ j
  have hWidth := endpointEvenBlockWidth_budget hd hm
  have hq : 4 ≤ q := hWidth.1
  have hb : 0 < b := by dsimp only [q] at hq; omega
  have hdPos : 0 < d := zero_lt_two.trans_le hd
  have hmReal : (2 : ℝ) ≤ m := by
    have hh : 2 ≤ m := by omega
    exact_mod_cast hh
  have hBudget : (q : ℝ) * d ≤ m := by exact_mod_cast hWidth.2.1
  have hUpper : (m : ℝ) ≤ 2 * (q : ℝ) * d := by exact_mod_cast hWidth.2.2
  have hYm (j : ℕ) : Measurable (Y j) := (measurable_pi_apply j).const_mul _
  have hInd : iIndepFun Y P := (iidCoefficient_independent ν).comp (fun j y => α j * y) (fun _ => by fun_prop)
  have hYGap (j : ℕ) : ∀ z : ℝ, (P.map (Y j)).real (Icc (z - r) (z + r)) ≤ 1 - p := by
    apply interval_nonconcentration_unit_multiply (measurable_pi_apply j) (hα j)
    intro z
    rw [(iidCoefficient_hasLaw ν j).map_eq]
    exact hGap z
  have hVD (i : Fin (2 * b)) (j : Fin d) : v (i, j) ∈ range (n + 1) := by
    apply Finset.mem_range.mpr
    have hh : endpointBlockIndex (i, j) < q * d := endpointBlockIndex_lt (i, j)
    exact hh.trans_le (hWidth.2.1.trans hn)
  have hNorm (i : Fin (2 * b)) (z : Fin d → ℝ) :
      endpointEvaluationCoercivity d ^ 2 * (∑ j, z j ^ 2) ≤
        ∑ j, ((Matrix.of (fun j l : Fin d => B j (v (i, l))) *ᵥ z) j) ^ 2 := by
    have hi : i.val ≤ q := i.isLt.le
    exact endpoint_power_block_sqNorm_lower hd hmReal c
      (fun k => endpointAnchorOffset_bounds hd ha haUpper k)
      (endpointAnchorOffset_separation hd a) hBudget hUpper i.val hi z
  have hSmall := measureReal_linearCoefficientJet_box_le hb hdPos hInd hYm v
    (endpointBlockIndex_injective (2 * b) d) B (range (n + 1)) hVD
    (endpointEvaluationCoercivity_pos hdPos) hr hp hpOne.le hε hNorm hYGap center
  have hEval (sample : ℕ → ℝ) (i : Fin d) : linearCoefficientJet B (range (n + 1)) (fun j => Y j sample) i =
      kacEval (fun j => α j * sample j) n (x i) := by
    dsimp only [linearCoefficientJet, B, kacEval, Y]
    apply sum_congr rfl
    intro j _hj
    ring
  simpa only [hEval] using hSmall

set_option maxHeartbeats 5000000 in
theorem uniform_endpoint_prefix_root_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p < 1)
    (hGap : ∀ z : ℝ, ν.real (Set.Icc (z-r) (z+r)) ≤ 1-p) :
      ∀ (d m n h : ℕ), 2 ≤ d → 4 * d ≤ m → m ≤ n + 1 →
        ∀ α : ℕ → ℝ, (∀ j, |α j| = 1) → ∀ H > 0,
          ((iidCoefficientMeasure ν).real (endpointPrefixRootEvent α n h (1 - 2 / (m : ℝ)) (1 - 1 / (m : ℝ)) H) ≤
            endpointEvaluationSmallBoxBound r p d m ((8 * H) * (2 / 3 : ℝ) ^ h)) ∧
          ((n : ℝ) ≤ 2 * m →
            (iidCoefficientMeasure ν).real (endpointPrefixRootEvent α n h (1 - 1 / (m : ℝ)) 1 H) ≤
              endpointEvaluationSmallBoxBound r p d m ((6 * Real.exp 1 * H) * (2 / 3 : ℝ) ^ h)) := by
  have hSampling := uniform_endpoint_evaluation_small_box hr hp hpOne hGap
  intro d m n h hd hm hn α hα H hH
  have hmReal : (2 : ℝ) ≤ m := by
    have hh : 2 ≤ m := by omega
    exact_mod_cast hh
  have hmPos : 0 < (m : ℝ) := by linarith only [hmReal]
  constructor
  · have hBox := hSampling d m n hd hm hn (7 / 5) (by norm_num) le_rfl α hα
      ((8 * H) * (2 / 3 : ℝ) ^ h) (by positivity) (fun _ => 0)
    refine (measureReal_mono ?_).trans hBox
    intro sample hSample i
    have hPoint := ordinary_endpoint_roots_force_anchor_values (fun j => α j * sample j) n h hmReal hH.le hSample.1 hSample.2
      (endpointPowerNode (m : ℝ) (endpointAnchorOffset d (7 / 5)) i) (endpoint_ordinary_anchor_mem hd hmPos i)
    simpa only [sub_zero] using hPoint
  · intro hnUpper
    have hBox := hSampling d m n hd hm hn (2 / 5) (by norm_num) (by norm_num) α hα
      ((6 * Real.exp 1 * H) * (2 / 3 : ℝ) ^ h) (by positivity) (fun _ => 0)
    refine (measureReal_mono ?_).trans hBox
    intro sample hSample i
    have hPoint := terminal_endpoint_roots_force_anchor_values (fun j => α j * sample j) n h
      (show (1 : ℝ) ≤ m by linarith only [hmReal]) hH.le hnUpper hSample.1 hSample.2
      (endpointPowerNode (m : ℝ) (endpointAnchorOffset d (2 / 5)) i) (endpoint_terminal_anchor_mem hd hmPos i)
    simpa only [sub_zero] using hPoint

set_option maxHeartbeats 5000000 in
theorem uniform_endpoint_strip_on_prefix_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpOne : p < 1)
    (hGap : ∀ z : ℝ, ν.real (Set.Icc (z-r) (z+r)) ≤ 1-p) :
      ∀ (b S d n h : ℕ), S ≤ b → 2 ≤ d → 4 * d ≤ 2 ^ (b - S) →
        2 ^ b ≤ n + 1 → (n : ℝ) ≤ 2 * (2 : ℝ) ^ b →
        ∀ α : ℕ → ℝ, (∀ j, |α j| = 1) → ∀ H > 0,
          (iidCoefficientMeasure ν).real
            (endpointPrefixRootEvent α n ((S + 1) * h) (1 - (2 : ℝ) ^ S / (2 : ℝ) ^ b) 1 H) ≤
              endpointStripOnPrefixBound r p b S d h H := by
  classical
  have hTail := uniform_endpoint_prefix_root_tail hr hp hpOne hGap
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

end KacChapterSeven
