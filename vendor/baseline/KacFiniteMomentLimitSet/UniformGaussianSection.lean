import KacFiniteMomentLimitSet.GaussianSectionPointTail
import KacFiniteMomentLimitSet.ComplexGridEventTail
import KacFiniteMomentLimitSet.CommonPathCouplings
import KacLimitSet2611.GaussianCoefficientTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def gaussianEnvelopeConstant : ℝ := Classical.choose gaussianCoefficient_envelope_tail

theorem gaussianEnvelopeConstant_nonneg : 0 ≤ gaussianEnvelopeConstant :=
  (Classical.choose_spec gaussianCoefficient_envelope_tail).1

theorem gaussian_envelope_tail_of_preserving {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {Z : Ω → ℕ → ℝ}
    (hZ : MeasurePreserving Z R gaussianCoefficientMeasure) {T : ℝ} (hT : 1 ≤ T) :
    R.real {ω | ∃ j : ℕ, T * ((j : ℝ) + 1) < |Z ω j|} ≤ gaussianEnvelopeConstant * Real.exp (-T) := by
  let E := {ω : ℕ → ℝ | ∃ j : ℕ, T * ((j : ℝ) + 1) < |ω j|}
  have h := (Classical.choose_spec gaussianCoefficient_envelope_tail).2 T hT
  have hReal : gaussianCoefficientMeasure.real E ≤ gaussianEnvelopeConstant * Real.exp (-T) := by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    exact ENNReal.toReal_ofReal (mul_nonneg gaussianEnvelopeConstant_nonneg (Real.exp_pos _).le)
  exact (measureReal_preimage_le_of_preserving hZ E).trans hReal

theorem gaussian_complex_section_rectangle_tail {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {Z : Ω → ℕ → ℝ}
    (hZ : MeasurePreserving Z R gaussianCoefficientMeasure) {σ T u a b h δ ε : ℝ}
    (hσ : |σ| = 1) (hT : 1 ≤ T) (hu : 0 < u) {n N : ℕ} (hn : n ≤ N)
    (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) (hh₁ : h ≤ 1 / 4) (hδ : 0 < δ)
    (hPoint : gaussianSectionThreshold u ≤ ε / 2)
    (hGrid : 2 * (10 * (T * ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ 2) * δ ≤ ε / 2) :
    R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε <
      ‖complexNormalizedSection (fun j => σ ^ j * Z ω (n - j)) n z‖} ≤
        gaussianEnvelopeConstant * Real.exp (-T) +
          (((⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) : ℕ) : ℝ) * (4 * Real.exp (-u)) := by
  classical
  let E := {ω : Ω | ∀ j : ℕ, |Z ω j| ≤ T * ((j : ℝ) + 1)}
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hε : 0 ≤ ε := by
    have hThreshold : 0 ≤ gaussianSectionThreshold u := by unfold gaussianSectionThreshold; positivity
    linarith only [hThreshold, hPoint]
  have hEnvelope : R.real Eᶜ ≤ gaussianEnvelopeConstant * Real.exp (-T) := by
    simpa only [E, Set.compl_setOf, not_forall, not_le] using gaussian_envelope_tail_of_preserving hZ hT
  have hClip : R.real {ω | ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ h ∧ ε <
      ‖complexNormalizedSection (fun j => σ ^ j * Z ω (n - j)) n z‖} ≤
      R.real Eᶜ + (((⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) : ℕ) : ℝ) * (4 * Real.exp (-u)) := by
    apply complex_rectangle_tail_on_good_event
      (fun ω z => complexNormalizedSection (fun j => σ ^ j * Z ω (n - j)) n z) E
      hab hh hδ (by positivity) hε (by positivity) hGrid
    · intro ω hω z hz w hw
      have hCoeff : ∀ j ≤ n, |σ ^ j * Z ω (n - j)| ≤ T * ((N : ℝ) + 1) := by
        intro j hj
        rw [abs_mul, abs_pow, hσ, one_pow, one_mul]
        have hIndex : n - j ≤ N := (Nat.sub_le n j).trans hn
        have hCast : ((n - j : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hIndex
        exact (hω (n - j)).trans (mul_le_mul_of_nonneg_left (by linarith only [hCast]) hT₀)
      have hLip := complexNormalizedSection_strip_lipschitz (mul_nonneg hT₀ (by positivity)) hCoeff
        ⟨ha.trans hw.1.1, hw.2.trans hh₁⟩ ⟨ha.trans hz.1.1, hz.2.trans hh₁⟩
      have hM : 10 * (T * ((N : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 ≤
          10 * (T * ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ 2 := by
        gcongr
      exact hLip.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    · intro z hz
      apply (measureReal_mono (fun ω hω => lt_of_le_of_lt hPoint hω)).trans
      exact gaussian_complex_section_point_tail hZ hσ hu n (ha.trans hz.1.1) (hz.2.trans hh₁)
  exact hClip.trans (add_le_add hEnvelope le_rfl)

end KacFiniteMomentLimitSet
