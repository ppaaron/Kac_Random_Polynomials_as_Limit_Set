import KacFiniteMomentLimitSet.FiniteMomentAnnulusCountTail
import KacFiniteMomentLimitSet.SublinearDyadicDegree
import KacFiniteMomentLimitSet.OutlierRows
import KacFiniteMomentLimitSet.CommonPathCouplings
import KacFiniteMomentLimitSet.DyadicAnalyticScales
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 3200000 in
theorem finite_moment_sublinear_large_scale_annuli_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (R : ℕ → ℕ) (S : ℕ → Finset (Bool × ℕ))
    (hR : Tendsto (fun b => (R b : ℝ) / dyadicLogScale b) atTop (𝓝 0))
    (hS : ∀ b, S b ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range (R b))
    (hScales : ∀ᶠ b : ℕ in atTop, ∀ s ∈ S b, (dyadicLogScale b) ^ 3 ≤ (2 : ℝ) ^ s.2) :
    ∀ ρ > 0, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ s ∈ S b, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) ≤
        ρ * dyadicLogScale b := by
  classical
  obtain ⟨L, hL, hBackend⟩ := finite_moment_dyadic_annulus_count_tail hp.le hM hMean0 hSecond1 α hα
  obtain ⟨B, hB, hBudgetAE⟩ := ae_dyadic_outlier_budget (zero_lt_one.trans_le hL) hp hM
  intro ρ hρ
  obtain ⟨T₀, hT₀, δ, hδ, hTail⟩ := hBackend B hB.le ρ hρ 2 (by norm_num)
  have hPositive : ∀ᶠ b : ℕ in atTop, 0 < dyadicLogScale b :=
    dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))
  have hHeight := eventually_sublinear_dyadic_height_budget dyadicLogScale R hPositive hR hδ
  have hSize : ∀ᶠ b : ℕ in atTop, 16384 ≤ ρ * dyadicLogScale b :=
    (dyadicLogScale_tendsto.const_mul_atTop hρ).eventually (eventually_ge_atTop (16384 : ℝ))
  let Q (b : ℕ) (ξ : ℕ → ℝ) : Prop :=
    ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), rowOutlierBudget L n ξ ≤ B * dyadicLogScale b →
      (∑ s ∈ S b, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) ≤ ρ * dyadicLogScale b
  have hExceptions : ∀ᶠ b : ℕ in atTop, ∃ E : Set (ℕ → ℝ),
      (iidCoefficientMeasure ν).real E ≤ 1024 * Real.exp (-dyadicLogScale b) ∧
        ∀ ξ ∉ E, Q b ξ := by
    filter_upwards [hHeight, hSize, hScales,
      dyadicLogScale_tendsto.eventually (eventually_ge_atTop (4 * B + 18)),
      dyadicLogScale_tendsto.eventually (eventually_linear_cap_dyadic_degree_cut hρ),
      dyadicLogScale_tendsto.eventually (eventually_large_shallow_scale_geometry hT₀)]
      with b hHeight hSize hScales hT hCut hScale
    let F := Finset.Ico (2 ^ b) (2 * 2 ^ b)
    let G (n : ℕ) : Set (ℕ → ℝ) :=
      {ξ | (∑ i ∈ Finset.range (n + 1), logarithmicOutlierCost L i (ξ i)) ≤ B * dyadicLogScale b} ∩
      {ξ | ρ * dyadicLogScale b ≤ ∑ s ∈ S b, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
    let E (n : F) : Set (ℕ → ℝ) := reverseCoefficientPrefix n.val ⁻¹' G n.val
    have hEach (n : F) : (iidCoefficientMeasure ν).real (E n) ≤ 1024 * Real.exp (-(2 * dyadicLogScale b)) := by
      have hn : Real.exp (dyadicLogScale b) ≤ (n.val : ℝ) := by
        rw [dyadicLogScale_exp]
        exact_mod_cast (Finset.mem_Ico.mp n.property).1
      have hBound := hTail (S b) n.val (R b) (dyadicLogScale b) hT hSize hHeight.1 (hS b)
        (fun s hs => (hScale s.2 (hScales s hs)).1)
        (fun s hs => (hScale s.2 (hScales s hs)).2) hScales
        (fun s hs => hCut (R b) s.2 n.val hHeight.2
          (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_product.mp (hS b hs)).2)) hn)
      exact (measureReal_preimage_le_of_preserving (measurePreserving_reverseCoefficientPrefix ν n.val) (G n.val)).trans hBound
    refine ⟨⋃ n : F, E n, ?_, ?_⟩
    · calc
        _ ≤ ∑ n : F, (iidCoefficientMeasure ν).real (E n) := measureReal_iUnion_fintype_le E
        _ ≤ ∑ _n : F, 1024 * Real.exp (-(2 * dyadicLogScale b)) := Finset.sum_le_sum (fun n _ => hEach n)
        _ = 1024 * Real.exp (-dyadicLogScale b) := by
          have hCard : F.card = 2 ^ b := by dsimp only [F]; rw [Nat.card_Ico]; omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hCard, nsmul_eq_mul]
          rw [← dyadicLogScale_exp]
          calc
            _ = 1024 * (Real.exp (dyadicLogScale b) * Real.exp (-(2 * dyadicLogScale b))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · intro ξ hOutside n hn hBudget
      apply (lt_of_not_ge ?_).le
      intro hCount
      apply hOutside
      apply Set.mem_iUnion.mpr
      refine ⟨⟨n, hn⟩, ?_⟩
      exact ⟨hBudget, hCount⟩
  have hSummable : Summable (fun b => 1024 * Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left 1024
  have hConditional := ae_eventually_of_eventually_summable_exceptions Q _ hSummable hExceptions
  filter_upwards [hConditional, hBudgetAE] with ξ hConditional hBudget
  filter_upwards [hConditional, hBudget] with b hb hBudget
  intro n hn
  exact hb n hn (hBudget n hn).le

end KacFiniteMomentLimitSet
