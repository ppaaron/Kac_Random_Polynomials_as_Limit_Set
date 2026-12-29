import Mathlib

set_option autoImplicit false

open MeasureTheory Filter Set

namespace KacSecondMomentLimitSet

theorem measureReal_le_of_ae_eventually_included
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Set Ω) (F : ℕ → Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (hInclude : ∀ᵐ sample ∂P, sample ∈ E → ∀ᶠ n : ℕ in atTop, sample ∈ F n)
    (hBound : ∀ᶠ n : ℕ in atTop, P.real (F n) ≤ c) :
    P.real E ≤ c := by
  let S (N : ℕ) := E ∩ ⋂ n, ⋂ (_ : N ≤ n), F n
  have hMon : Monotone S := by
    intro N M hNM sample hSample
    exact ⟨hSample.1, mem_iInter.mpr (fun n => mem_iInter.mpr (fun hMn =>
      mem_iInter.mp (mem_iInter.mp hSample.2 n) (hNM.trans hMn)))⟩
  have hSub : E ≤ᵐ[P] ⋃ N, S N := by
    filter_upwards [hInclude] with sample hSample hIn
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hSample hIn)
    exact mem_iUnion.mpr ⟨N, hIn, mem_iInter.mpr (fun n => mem_iInter.mpr (hN n))⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hBound
  have hEN : P E ≤ ENNReal.ofReal c := by
    apply (measure_mono_ae hSub).trans
    rw [hMon.measure_iUnion]
    apply iSup_le
    intro N
    have hSubset : S N ⊆ F (max N N₀) := fun sample hSample =>
      mem_iInter.mp (mem_iInter.mp hSample.2 _) (le_max_left _ _)
    have hReal := ENNReal.ofReal_le_ofReal (hN₀ (max N N₀) (le_max_right _ _))
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] at hReal
    exact (measure_mono hSubset).trans hReal
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEN).trans_eq (ENNReal.toReal_ofReal hc)

end KacSecondMomentLimitSet
