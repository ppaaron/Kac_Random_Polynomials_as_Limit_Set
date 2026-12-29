import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def lateVisit {Ω : Type*} (D : ℕ → Set Ω) (m : ℕ) :=
  {x | ∃ b ≥ m, x ∈ D b}

/-- A single cutoff works for every probability measure satisfying the same
summable bounds. Measurability of the events is unnecessary here. -/
theorem uniform_late_visit {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ → ℝ} (hp : ∀ b, 0 ≤ p b) (hs : Summable p)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ (P : Measure Ω) [IsProbabilityMeasure P] (D : ℕ → Set Ω),
      (∀ b ≥ m, P.real (D b) ≤ p b) → P.real (lateVisit D m) ≤ η := by
  filter_upwards [(tendsto_sum_nat_add p).eventually (eventually_le_nhds hη)] with m hm
  intro P _ D hd
  have hsub : lateVisit D m ⊆ ⋃ i, D (i+m) := by
    rintro x ⟨b,hb,hx⟩
    exact mem_iUnion.mpr ⟨b-m,by rwa [Nat.sub_add_cancel hb]⟩
  apply le_trans _ hm
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun i => hp (i+m))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => hp (i+m)) ((summable_nat_add_iff m).mpr hs)]
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_tsum
  intro i
  have h := ENNReal.ofReal_le_ofReal (hd (i+m) (Nat.le_add_left _ _))
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

end KacChapterSeven
