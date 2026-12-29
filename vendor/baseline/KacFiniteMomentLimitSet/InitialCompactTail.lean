import KacFiniteMomentLimitSet.InitialCompactLimits
import KacFiniteMomentLimitSet.GeometricAnchorRates
import KacFiniteMomentLimitSet.InitialOutlierTail
import KacFiniteMomentLimitSet.FiniteMomentCompactRootTail
import KacFiniteMomentLimitSet.PolynomialExpDominance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem eventually_initial_anchor_degree {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      initialWindowOutlierCap A T + initialWindowAnchorCap C T ≤ n := by
  obtain ⟨H, hH, hDom⟩ := exists_exp_dominates_shifted_power
    (show 0 ≤ C + 2 by linarith only [hC]) (by norm_num : (0 : ℝ) < 1) 1
  filter_upwards [eventually_ge_atTop H,
    (initialWindowOutlierCap_div_linear_tendsto hA).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with T hT hOut
  intro n hn
  have hTone : 1 ≤ T := hH.trans hT
  have hTpos : 0 < T := zero_lt_one.trans_le hTone
  have hK : (initialWindowOutlierCap A T : ℝ) ≤ T := by
    simpa only [one_mul] using (div_le_iff₀ hTpos).mp hOut
  have hV := Nat.ceil_lt_add_one (show 0 ≤ C * T by positivity)
  have hSum : ((initialWindowOutlierCap A T + initialWindowAnchorCap C T : ℕ) : ℝ) ≤
      (C + 2) * (1 + T) ^ 1 := by
    dsimp only [initialWindowAnchorCap]
    push_cast
    nlinarith only [hK, hV, hTone, hC]
  have hDom' : (C + 2) * (1 + T) ^ 1 ≤ Real.exp T := by
    simpa only [one_mul] using hDom T hT
  exact_mod_cast hSum.trans (hDom'.trans hn)

set_option maxHeartbeats 2400000 in
theorem finite_moment_initial_compact_count_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hrR : r < Real.exp (-2 * c))
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      (iidCoefficientMeasure ν).real
        {ξ | ρ * T ≤ ∑ σ : Bool, (realRootCount
          (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)} ≤
        K * Real.exp (-(D * T)) := by
  classical
  let d := -Real.log (r / Real.exp (-2 * c))
  let g := -Real.log (1 - Real.exp (-c))
  have hd : 0 < d := neg_pos.mpr (Real.log_neg (div_pos hr (Real.exp_pos _))
    ((div_lt_one (Real.exp_pos _)).mpr hrR))
  have hGap : 0 < 1 - Real.exp (-c) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hg : 0 ≤ g := neg_nonneg.mpr (Real.log_nonpos hGap.le
    (by linarith only [Real.exp_pos (-c)]))
  have hJ : 0 < 1 + g / d := by positivity
  let a := ρ / (8 * (1 + g / d))
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨L₀, η, hL₀, hη, hηOne, hBackend⟩ :=
    finite_moment_compact_root_tail_on_small_outlier_event (by linarith only [hp] : 1 ≤ p)
      hM hMean0 hSecond1 α hα hc hr hrR
  obtain ⟨q, C, K, hq, hqOne, hC, hK, hRate⟩ :=
    exists_geometric_anchor_tail_rates ha hη hηOne hD
  obtain ⟨b, hb, hRoot⟩ := hBackend q hq hqOne.le
  let A := 2 * D / p
  have hp0 : 0 < p := by linarith only [hp]
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hARate : (p / 2) * A = D := by dsimp only [A]; field_simp
  let K' := Real.exp (finiteOutlierMomentConstant ν p) + K
  refine ⟨K', by dsimp only [K']; positivity, ?_⟩
  have hLimit := initial_compact_budget_limit (zero_lt_one.trans_le hL₀)
    hA hC.le ha.le hb (c := c) (r := r)
  have hValue : a * (1 + (-Real.log (1 - Real.exp (-c))) /
      (-Real.log (r / Real.exp (-2 * c)))) = ρ / 8 := by
    change (ρ / (8 * (1 + g / d))) * (1 + g / d) = ρ / 8
    field_simp
  rw [hValue] at hLimit
  have hBudget : ∀ᶠ T : ℝ in atTop,
      2 * (compactDeletedRootBudget (initialWindowCut L₀ T) b c r
        (initialWindowOutlierCap A T) (initialWindowAnchorCap C T) (initialWindowSmallCap a T) + 1) < ρ * T := by
    have hInv : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hLim : Tendsto (fun T : ℝ => 2 *
        (compactDeletedRootBudget (initialWindowCut L₀ T) b c r
          (initialWindowOutlierCap A T) (initialWindowAnchorCap C T) (initialWindowSmallCap a T) / T + 1 / T))
        atTop (𝓝 (ρ / 4)) := by
      convert (hLimit.add hInv).const_mul 2 using 1 <;> ring
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hLim.eventually (eventually_lt_nhds (by linarith only [hρ] : ρ / 4 < ρ))] with T hT hSmall
    have hEq : 2 * (compactDeletedRootBudget (initialWindowCut L₀ T) b c r
        (initialWindowOutlierCap A T) (initialWindowAnchorCap C T) (initialWindowSmallCap a T) / T + 1 / T) =
        (2 * (compactDeletedRootBudget (initialWindowCut L₀ T) b c r
          (initialWindowOutlierCap A T) (initialWindowAnchorCap C T) (initialWindowSmallCap a T) + 1)) / T := by ring
    rw [hEq] at hSmall
    exact (div_lt_iff₀ hT).mp hSmall
  filter_upwards [eventually_gt_atTop (0 : ℝ), hBudget,
    eventually_initial_anchor_degree hA hC.le] with T hT hBudget hDegree
  intro n hn
  let G : Set (ℕ → ℝ) := {ξ | (finiteOutlierIndices
    (outlierThreshold (initialWindowCut L₀ T)) n ξ).card ≤ initialWindowOutlierCap A T}
  let O : Set (ℕ → ℝ) := {ξ | (initialWindowOutlierCap A T : ℝ) ≤
    ((finiteOutlierIndices (outlierThreshold (initialWindowCut L₀ T)) n ξ).card : ℝ)}
  let B : Set (ℕ → ℝ) := {ξ | 2 * (compactDeletedRootBudget (initialWindowCut L₀ T) b c r
    (initialWindowOutlierCap A T) (initialWindowAnchorCap C T) (initialWindowSmallCap a T) + 1) <
      ∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)}
  have hSub : {ξ | ρ * T ≤ ∑ σ : Bool, (realRootCount
      (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)} ⊆ O ∪ (G ∩ B) := by
    intro ξ hξ
    by_cases hG : ξ ∈ G
    · exact Or.inr ⟨hG, hBudget.trans_le hξ⟩
    · apply Or.inl
      change (initialWindowOutlierCap A T : ℝ) ≤ _
      exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hG))
  have hOut := initial_window_outlier_count_tail hp hM hL₀ hA hT n
  have hRoots := hRoot (initialWindowCut L₀ T)
    (initialWindowCut_lower (zero_le_one.trans hL₀) hT.le) n
    (initialWindowOutlierCap A T) (initialWindowAnchorCap C T) (initialWindowSmallCap a T) (hDegree n hn)
  have hRoots' : (iidCoefficientMeasure ν).real (G ∩ B) ≤ K * Real.exp (-(D * T)) :=
    hRoots.trans (hRate T hT.le)
  have hOut' : (iidCoefficientMeasure ν).real O ≤
      Real.exp (finiteOutlierMomentConstant ν p) * Real.exp (-(D * T)) := by
    refine hOut.trans_eq ?_
    rw [hARate, Real.exp_sub, Real.exp_neg]
    ring
  exact (measureReal_mono hSub).trans ((measureReal_union_le O (G ∩ B)).trans
    ((add_le_add hOut' hRoots').trans_eq (by dsimp only [K']; ring)))

end KacFiniteMomentLimitSet
