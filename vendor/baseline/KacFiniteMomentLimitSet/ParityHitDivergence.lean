import KacFiniteMomentLimitSet.ParityBlockOwners
import KacLimitSet2611.IndependentBlockLimsup

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace KacFiniteMomentLimitSet

theorem frequent_parity_dyadic_blocks {Q : ℕ → Prop} (hQ : ∃ᶠ b : ℕ in atTop, Q b) :
    (∃ᶠ j : ℕ in atTop, Q (parityDyadicBlock 0 j)) ∨
      (∃ᶠ j : ℕ in atTop, Q (parityDyadicBlock 1 j)) := by
  by_contra h
  have h₀ : ∀ᶠ j : ℕ in atTop, ¬Q (parityDyadicBlock 0 j) := not_frequently.mp (not_or.mp h).1
  have h₁ : ∀ᶠ j : ℕ in atTop, ¬Q (parityDyadicBlock 1 j) := not_frequently.mp (not_or.mp h).2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h₀
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h₁
  obtain ⟨b, hb, hB⟩ := frequently_atTop.mp hQ (2 * max N₀ N₁ + 3)
  let j := (b - 1) / 2
  have hj₀ : N₀ ≤ j := by dsimp only [j]; have h := le_max_left N₀ N₁; omega
  have hj₁ : N₁ ≤ j := by dsimp only [j]; have h := le_max_right N₀ N₁; omega
  have hCases : b = parityDyadicBlock 0 j ∨ b = parityDyadicBlock 1 j := by
    dsimp only [j, parityDyadicBlock]
    omega
  rcases hCases with h | h
  · exact hN₀ j hj₀ (h ▸ hB)
  · exact hN₁ j hj₁ (h ▸ hB)

theorem exists_parity_divergent_of_ae_frequent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : ℕ → Set Ω) (hFreq : ∀ᵐ ω ∂P, ∃ᶠ b : ℕ in atTop, ω ∈ E b) :
    ∃ r : ℕ, r < 2 ∧ ∑' j : ℕ, P (E (parityDyadicBlock r j)) = ⊤ := by
  by_contra h
  have hFinite (r : ℕ) (hr : r < 2) : (∑' j : ℕ, P (E (parityDyadicBlock r j))) ≠ ⊤ := by
    intro hTop
    exact h ⟨r, hr, hTop⟩
  have h₀ := ae_eventually_notMem (hFinite 0 (by norm_num))
  have h₁ := ae_eventually_notMem (hFinite 1 (by norm_num))
  have hFalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hFreq, h₀, h₁] with ω hF h₀ h₁
    rcases frequent_parity_dyadic_blocks hF with h | h
    · exact h h₀
    · exact h h₁
  obtain ⟨ω, hω⟩ := hFalse.exists
  exact hω

end KacFiniteMomentLimitSet
