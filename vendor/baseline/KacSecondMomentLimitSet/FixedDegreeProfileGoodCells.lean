import KacSecondMomentLimitSet.PolynomialSechProfiles

set_option autoImplicit false

open Polynomial Set Finset Filter KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem fixed_degree_profile_good_cell_cover (q : ℕ) {ρ η M : ℝ}
    (hρ : ρ ≤ 1 / 1000) (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P : ℝ[X]), P.natDegree ≤ q → ∀ a : ℝ, 2 ≤ a →
      ∃ B : Finset (Fin N), (B.card : ℝ) ≤ C ∧ ∀ i ∉ B,
        (AnalyticOnNhd ℂ (complexPolynomialSechProfile P)
          (closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) ∧
          ∀ z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ,
            ‖complexPolynomialSechProfile P z‖ ≤ η) ∨
        (∀ u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1), M < |polynomialSechProfile P u|) := by
  let K := sparseComplexInterpolationConstant (q + 1)
  have hK : 0 ≤ K := sparseComplexInterpolationConstant_nonneg (q + 1)
  have hLarge : ∀ᶠ r : ℝ in atTop, max (K / η) (M + 1) < Real.exp r :=
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨r, hr, hExp⟩ := ((eventually_ge_atTop (0 : ℝ)).and hLarge).exists
  have hMExp : M < Real.exp r := by
    have hh := (le_max_right (K / η) (M + 1)).trans_lt hExp
    linarith only [hh]
  have hSmallK : K * Real.exp (-r) ≤ η := by
    have hh := (le_max_left (K / η) (M + 1)).trans_lt hExp
    have hMultiply := (div_lt_iff₀ hη).mp hh
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos r)).mpr
    nlinarith only [hMultiply]
  let C := (4 * ((q : ℝ) + 1) ^ 2 + 1) * (128 * ((q : ℝ) + 1) * (1 + r) + 4 + 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N P hP a ha
  obtain ⟨B, hB, hAlternative⟩ := fixed_degree_profile_transition_cover (N := N) P hP ha hr (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨B, by simpa only [C, show (2 : ℝ) * 2 = 4 by norm_num] using hB, ?_⟩
  intro i hi
  rcases hAlternative i hi with hSmall | hLarge
  · left
    have haCell : 2 ≤ a + (i.val : ℝ) := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hTube := fixed_degree_small_real_profile_tube P hP (l := 1) haCell hρ (Real.exp_pos (-r)).le
      (fun u hu => (hSmall u hu).le)
    exact ⟨hTube.1, fun z hz => (hTube.2 z hz).trans hSmallK⟩
  · right
    intro u hu
    exact hMExp.trans (hLarge u ⟨hu.1, by linarith only [hu.2]⟩)

end KacSecondMomentLimitSet
