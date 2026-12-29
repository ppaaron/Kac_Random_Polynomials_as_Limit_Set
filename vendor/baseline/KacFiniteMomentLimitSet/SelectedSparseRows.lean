import KacFiniteMomentLimitSet.RevealedSparseData
import KacFiniteMomentLimitSet.SelectedRows

set_option autoImplicit false

/-! A selector determined by the common auxiliary array still sees the
single-row retained-support bound. This connects the actual retained
coefficients to the independent-selection step; no row-count factor occurs. -/

open MeasureTheory ProbabilityTheory Set Filter

namespace KacFiniteMomentLimitSet

theorem selected_retained_support_probability_bound
    {Ω Γ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (X : Ω → ℕ → ℝ) (hX : MeasurePreserving X P (KacLimitSet2611.iidCoefficientMeasure ν))
    (G : Ω → Γ) (hG : Measurable G) {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hData : IndepFun (fun ω => fun j => revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X ω j)) G P)
    (select : Γ → ι) (hSelect : ∀ i, MeasurableSet {g | select g = i}) (degree : ι → ℕ) :
    P.real {ω | (retainedSupport m p (degree (select (G ω))) (X ω)).Nonempty} ≤
      (1 + 1 / tailExponent p) * (∫ x : ℝ, |x| ^ p ∂ν) * (m : ℝ) ^ (-tailExponent p) := by
  let D (ω : Ω) := fun j => revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X ω j)
  let bad (i : ι) := {ω | (retainedSupport m p (degree i) (X ω)).Nonempty}
  let E (i : ι) := {ξ : ℕ → ℝ | (retainedSupport m p (degree i) ξ).Nonempty}
  have hE (i : ι) : MeasurableSet (E i) := retained_support_event_measurable m (degree i) p
  have hD : Measurable D := measurable_pi_lambda _ (fun j =>
    (revealedCoefficient_measurable _).comp ((measurable_pi_apply j).comp hX.measurable))
  have hBadEq (i : ι) : bad i = D ⁻¹' E i := by
    ext ω
    change (retainedSupport m p (degree i) (X ω)).Nonempty ↔ (retainedSupport m p (degree i) (D ω)).Nonempty
    rw [retainedSupport_revealed hm hp (degree i) (X ω)]
  have hInd (i : ι) : IndepSet {ω | select (G ω) = i} (bad i) P := by
    rw [hBadEq i]
    exact ((indepFun_iff_indepSet_preimage hD hG).mp hData
      (E i) {g | select g = i} (hE i) (hSelect i)).symm
  apply selected_bad_probability_le (fun ω => select (G ω)) bad
    (fun i => (hSelect i).preimage hG) hInd
  intro i
  have hLaw : P.real (bad i) = (KacLimitSet2611.iidCoefficientMeasure ν).real (E i) := by
    change P.real (X ⁻¹' E i) = _
    rw [← map_measureReal_apply hX.measurable (hE i), hX.map_eq]
  rw [hLaw]
  exact retained_support_probability_power_bound hm hp hM (degree i)

theorem ae_eventually_no_selected_retained_support
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : ℕ → Type*} [∀ b, Fintype (ι b)]
    (X : Ω → ℕ → ℝ) (hX : MeasurePreserving X P (KacLimitSet2611.iidCoefficientMeasure ν))
    (G : ℕ → Ω → Γ) (hG : ∀ b, Measurable (G b))
    (m : ℕ → ℕ) (hm : ∀ b, 0 < m b) {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hData : ∀ b, IndepFun (fun ω => fun j => revealedCoefficient ((m b : ℝ) ^ (2 / (p + 2))) (X ω j)) (G b) P)
    (select : (b : ℕ) → Γ → ι b) (hSelect : ∀ b i, MeasurableSet {g | select b g = i})
    (degree : (b : ℕ) → ι b → ℕ)
    (hs : Summable (fun b => (m b : ℝ) ^ (-tailExponent p))) :
    ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop,
      ¬(retainedSupport (m b) p (degree b (select b (G b ω))) (X ω)).Nonempty := by
  let C := (1 + 1 / tailExponent p) * (∫ x : ℝ, |x| ^ p ∂ν)
  let E (b : ℕ) := {ω | (retainedSupport (m b) p (degree b (select b (G b ω))) (X ω)).Nonempty}
  have hBound (b : ℕ) : P.real (E b) ≤ C * (m b : ℝ) ^ (-tailExponent p) :=
    selected_retained_support_probability_bound X hX (G b) (hG b) (hm b) hp hM
      (hData b) (select b) (hSelect b) (degree b)
  have hSum : Summable (fun b => P.real (E b)) :=
    (hs.mul_left C).of_nonneg_of_le (fun _ => measureReal_nonneg) hBound
  exact KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hSum

end KacFiniteMomentLimitSet
