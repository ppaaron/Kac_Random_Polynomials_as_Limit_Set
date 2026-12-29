import KacFiniteMomentLimitSet.ProductPathLaws
import KacLimitSet2611.ExponentialCoefficientLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem independent_row_splice_preserving
    {Ω : ℕ → Type*} [∀ b, MeasurableSpace (Ω b)]
    (Q : (b : ℕ) → Measure (Ω b)) [∀ b, IsProbabilityMeasure (Q b)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (X : (b : ℕ) → Ω b → ℕ → ℝ)
    (hX : ∀ b, MeasurePreserving (X b) (Q b) (iidCoefficientMeasure ν))
    (owner : ℕ → ℕ) :
    MeasurePreserving (fun ω : (b : ℕ) → Ω b => fun i => X (owner i) (ω (owner i)) i)
      (Measure.infinitePi Q) (iidCoefficientMeasure ν) := by
  let A := Measure.infinitePi (fun _ : ℕ => iidCoefficientMeasure ν)
  let B := Measure.infinitePi (fun _ : ℕ × ℕ => ν)
  have hRows : MeasurePreserving (fun ω : (b : ℕ) → Ω b => fun b => X b (ω b)) (Measure.infinitePi Q) A := by
    refine ⟨measurable_pi_lambda _ (fun b => (hX b).measurable.comp (measurable_pi_apply b)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun b => (hX b).measurable)]
    simp_rw [fun b => (hX b).map_eq]
    rfl
  have hFlat : MeasurePreserving (MeasurableEquiv.curry ℕ ℕ ℝ).symm A B :=
    ⟨(MeasurableEquiv.curry ℕ ℕ ℝ).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun _ : ℕ => fun _ : ℕ => ν)⟩
  have hAll : iIndepFun (fun p : ℕ × ℕ => fun z : (ℕ × ℕ) → ℝ => z p) B :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => ν) (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hPick : MeasurePreserving (fun z : (ℕ × ℕ) → ℝ => fun i => z (owner i, i)) B (iidCoefficientMeasure ν) := by
    apply measurePreserving_iidCoefficientPaths
      (fun i (z : (ℕ × ℕ) → ℝ) => z (owner i, i))
      (fun _ => measurable_pi_apply _)
    · exact hAll.precomp (fun i j h => congrArg Prod.snd h)
    · intro i
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => ν) (owner i, i)).map_eq
  exact hPick.comp (hFlat.comp hRows)

end KacFiniteMomentLimitSet
