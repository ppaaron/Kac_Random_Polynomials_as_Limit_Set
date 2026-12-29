import Mathlib

/-! Equal single-time probabilities transfer eventual occurrence to frequent
occurrence. No independence between times is required. -/
open Filter MeasureTheory Set

namespace KacLimitSet2611

theorem ae_frequently_of_equal_measure_and_ae_eventually
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hEq : ∀ n, μ (A n) = μ (B n))
    (hEventually : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω∈A n) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω∈B n := by
  let S (N : ℕ) := ⋂ n, ⋂ (_ : N≤n), A n
  let T (N : ℕ) := ⋃ n, ⋃ (_ : N≤n), B n
  have hS (N : ℕ) : MeasurableSet (S N) :=
    MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ : N≤n => hA n))
  have hT (N : ℕ) : MeasurableSet (T N) :=
    MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ : N≤n => hB n))
  have hMon : Monotone S := by
    intro n m hnm ω hω
    exact mem_iInter.mpr (fun j => mem_iInter.mpr (fun hmj =>
      (mem_iInter.mp (mem_iInter.mp hω j)) (hnm.trans hmj)))
  have hCover : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, S N := by
    filter_upwards [hEventually] with ω hω
    obtain ⟨N,hN⟩ := eventually_atTop.mp hω
    exact mem_iUnion.mpr ⟨N,mem_iInter.mpr (fun n => mem_iInter.mpr (hN n))⟩
  have hFull := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hS)).mp hCover
  have hTail (N : ℕ) : ∀ᵐ ω ∂μ, ω ∈ T N := by
    apply (mem_ae_iff_prob_eq_one (hT N)).mpr
    apply le_antisymm (prob_le_one)
    rw [← hFull,hMon.measure_iUnion]
    apply iSup_le
    intro M
    have hSub : S M ⊆ A (max M N) :=
      fun _ h => mem_iInter.mp (mem_iInter.mp h (max M N)) (le_max_left _ _)
    calc
      _ ≤ μ (A (max M N)) := measure_mono hSub
      _ = μ (B (max M N)) := hEq _
      _ ≤ μ (T N) := measure_mono (fun _ h => mem_iUnion.mpr
        ⟨max M N,mem_iUnion.mpr ⟨le_max_right _ _,h⟩⟩)
  filter_upwards [ae_all_iff.mpr hTail] with ω hω
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hω N)
  obtain ⟨hN,hm⟩ := mem_iUnion.mp hn
  exact ⟨n,hN,hm⟩

end KacLimitSet2611

