import KacLimitSet2611.CompactZeroEvent
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! An independent atomless constant avoids the finitely many critical
values of every nonconstant polynomial. -/
open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

theorem complexPolynomial_separable_of_no_common_derivative_root
    {p : ℂ[X]} (hp : p≠0) (h : ∀ z, p.eval z=0 → p.derivative.eval z≠0) :
    p.Separable := by
  change IsCoprime p p.derivative
  by_contra hc
  have hR := (resultant_eq_zero_iff (f:=p) (g:=p.derivative)).mpr ⟨Or.inl hp,hc⟩
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits p)] at hR
  have hf : p.leadingCoeff ^ p.derivative.natDegree≠0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)
  have hz : (p.roots.map p.derivative.eval).prod=0 := (mul_eq_zero.mp hR).resolve_left hf
  obtain ⟨z,hz,hz0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  exact h z ((mem_roots hp).mp hz) hz0

theorem ae_atomless_constant_no_common_derivative_root
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    (P : Ω → ℂ[X])
    (hme : ∀ z, Measurable (fun ω => (P ω).eval z))
    (hmd : ∀ z, Measurable (fun ω => (P ω).derivative.eval z))
    (hD : ∀ᵐ ω ∂μ, (P ω).derivative ≠ 0) :
    ∀ᵐ u ∂μ.prod ν, ∀ z : ℂ, (P u.1).eval z+(u.2:ℂ)=0 → (P u.1).derivative.eval z≠0 := by
  let F (z : ℂ) (u : Ω × ℝ) := ‖(P u.1).eval z+(u.2:ℂ)‖+‖(P u.1).derivative.eval z‖
  have hm (z : ℂ) : Measurable (F z) :=
    (((hme z).comp measurable_fst).add (Complex.continuous_ofReal.measurable.comp measurable_snd)).norm.add
      (((hmd z).comp measurable_fst).norm)
  have hc (u : Ω × ℝ) : Continuous (fun z => F z u) :=
    ((P u.1).continuous.add continuous_const).norm.add (P u.1).derivative.continuous.norm
  have hz (z : ℂ) (u : Ω × ℝ) : F z u=0 ↔
      (P u.1).eval z+(u.2:ℂ)=0 ∧ (P u.1).derivative.eval z=0 := by
    unfold F
    rw [add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _),norm_eq_zero,norm_eq_zero]
  let B (k : ℕ) := {u : Ω × ℝ | ∃ z : Metric.closedBall (0:ℂ) (k:ℝ), F z u=0}
  have hB (k : ℕ) : MeasurableSet (B k) := by
    letI : CompactSpace (Metric.closedBall (0:ℂ) (k:ℝ)) := isCompact_iff_compactSpace.mp
      (isCompact_closedBall _ _)
    exact measurableSet_exists_zero_compact (fun (z : Metric.closedBall (0:ℂ) (k:ℝ)) u => F z u)
      (fun u => (hc u).comp continuous_subtype_val) (fun z => hm z) (fun _ _ => by unfold F; positivity)
  have hset : {u : Ω × ℝ | ∃ z : ℂ, (P u.1).eval z+(u.2:ℂ)=0 ∧ (P u.1).derivative.eval z=0} =
      ⋃ k, B k := by
    ext u
    constructor
    · rintro ⟨z,he,hd⟩
      obtain ⟨k,hk⟩ := exists_nat_ge ‖z‖
      have hk' : z∈Metric.closedBall (0:ℂ) (k:ℝ) := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hk
      exact mem_iUnion.mpr ⟨k,⟨⟨z,hk'⟩,(hz z u).mpr ⟨he,hd⟩⟩⟩
    · intro hu
      obtain ⟨k,⟨z,h⟩⟩ := mem_iUnion.mp hu
      exact ⟨z,(hz z u).mp h⟩
  have hGood : MeasurableSet {u : Ω × ℝ |
      ∀ z : ℂ, (P u.1).eval z+(u.2:ℂ)=0 → (P u.1).derivative.eval z≠0} := by
    have h := (MeasurableSet.iUnion hB).compl
    rw [←hset] at h
    convert h using 1
    ext u
    simp only [mem_setOf_eq,mem_compl_iff,not_exists,not_and]
  apply (Measure.ae_prod_iff_ae_ae hGood).mpr
  filter_upwards [hD] with ω hω
  let Z := {z : ℂ | z∈(P ω).derivative.roots}
  let R := (fun z : ℂ => -(P ω).eval z) '' Z
  have hZ : Z.Finite := Multiset.finite_toSet _
  have hR : R.Finite := hZ.image _
  have hX : (Complex.ofReal ⁻¹' R).Finite := hR.preimage Complex.ofReal_injective.injOn
  have hNull : ∀ᵐ x ∂ν, x∉Complex.ofReal ⁻¹' R := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hX.measure_zero ν
  filter_upwards [hNull] with x hx z he hd
  apply hx
  have hz' : z∈Z := (mem_roots hω).mpr hd
  exact ⟨z,hz',by linear_combination -he⟩

end KacLimitSet2611
