import KacFiniteMomentLimitSet.SelectedSparseRows

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace KacFiniteMomentLimitSet

theorem ae_eventually_no_selected_retained_support_arrays
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : ℕ → Type*} [∀ b, Fintype (ι b)]
    (X : ℕ → Ω → ℕ → ℝ)
    (hX : ∀ b, MeasurePreserving (X b) P (KacLimitSet2611.iidCoefficientMeasure ν))
    (G : ℕ → Ω → Γ) (hG : ∀ b, Measurable (G b))
    (m : ℕ → ℕ) (hm : ∀ b, 0 < m b) {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hData : ∀ᶠ b : ℕ in atTop, IndepFun
      (fun ω => fun j => revealedCoefficient ((m b : ℝ) ^ (2 / (p + 2))) (X b ω j)) (G b) P)
    (select : (b : ℕ) → Γ → ι b) (hSelect : ∀ b i, MeasurableSet {g | select b g = i})
    (degree : (b : ℕ) → ι b → ℕ)
    (hSum : Summable (fun b => (m b : ℝ) ^ (-tailExponent p))) :
    ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop,
      ¬(retainedSupport (m b) p (degree b (select b (G b ω))) (X b ω)).Nonempty := by
  let C := (1 + 1 / tailExponent p) * (∫ x : ℝ, |x| ^ p ∂ν)
  let E (b : ℕ) : Set Ω := {ω | (retainedSupport (m b) p (degree b (select b (G b ω))) (X b ω)).Nonempty}
  have hBound : ∀ᶠ b : ℕ in atTop, P.real (E b) ≤ C * (m b : ℝ) ^ (-tailExponent p) := by
    filter_upwards [hData] with b hb
    exact selected_retained_support_probability_bound (X b) (hX b) (G b) (hG b) (hm b) hp hM
      hb (select b) (hSelect b) (degree b)
  have hS : Summable (fun b => P.real (E b)) := by
    apply (hSum.mul_left C).of_norm_bounded_eventually_nat
    filter_upwards [hBound] with b hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using hb
  exact KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hS

end KacFiniteMomentLimitSet
