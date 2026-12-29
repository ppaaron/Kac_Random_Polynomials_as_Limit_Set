import KacFiniteMomentLimitSet.FilteredJetSmallBox
import KacFiniteMomentLimitSet.JetBoxExponentialRate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem uniform_admissible_filtered_jet_exponential_rate
    {Ω : Type*} [MeasurableSpace Ω]
    {r p a a₁ b η ε γ : ℝ} (hr : 0 < r) (hp : 0 < p) (hp₁ : p ≤ 1)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hab : a₁ < b) (hη : 0 < η) (hγ : 0 < γ)
    (hε : ε ≤ η / 16) (hGap : 8 * η ≤ b - a₁)
    (hBase : 1 ≤ 16 * Real.exp 1 * b / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * b / η) + 9 * η ^ 2 / a₁ +
      (Real.log (1 + 4 * b) + 1) * ε ≤ γ / 2)
    {L : ℝ} (hL : 0 < L) :
    ∃ T > 0, ∃ H ≥ 1, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hξm : ∀ i, Measurable (ξ i))
      (hν : ∀ i z, (μ.map (ξ i)).real (Icc (z - r) (z + r)) ≤ 1 - p),
      ∀ t h : ℝ, 0 < t → t ≤ T → H ≤ h →
      ∀ E J D : Finset ℕ,
        (E.card : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h →
        2 * J.card + 8 ≤ ⌊t⁻¹⌋₊ → kacOriginJetSupport t a b h \ J ⊆ D →
        ∀ z : Fin ⌊η * h⌋₊ → ℝ,
          μ.real {ω | ∀ j, |filteredNormalizedLogJet (finiteExponentFilter E) t ⌈a₁ * h⌉₊
            (kacOriginJetSupport t a b h) D (fun i => ξ i ω) j - z j| ≤ Real.exp (-γ * h)} ≤
              Real.exp (-(L * h)) := by
  have hden : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C := 60 / ((1 - Real.exp (-(1 / 4 : ℝ))) * Real.sqrt p)
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨T, hT, H, hH, hNumeric⟩ := exists_jet_box_numeric_exponential_rate
    (b := b) hC hη hγ hr hL
  let T₀ := min T (1 / 8)
  let H₀ := max H (8 / η)
  refine ⟨T₀, lt_min hT (by norm_num), H₀, hH.trans (le_max_left _ _), ?_⟩
  intro μ hμ ξ hξ hξm hν t h ht htT hHh E J D hLoss hHoles hD z
  have hh : 1 ≤ h := hH.trans ((le_max_left _ _).trans hHh)
  have hLarge : 8 ≤ η * h := by
    have hs := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hHh : 8 / η ≤ h)
    simpa only [mul_comm] using hs
  exact (admissible_filtered_logJet_small_box hξ hξm hr hp hp₁ hν ht
    (htT.trans (min_le_right _ _)) hh ha₁ ha hab hη hLarge hε hGap hBase hExponent
    E J D hLoss hHoles hD z).trans
      (hNumeric t h ht (htT.trans (min_le_left _ _)) ((le_max_left _ _).trans hHh))

end KacFiniteMomentLimitSet
