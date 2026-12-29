import KacSecondMomentLimitSet.ProductMonotoneAssociation

set_option autoImplicit false

open MeasureTheory Set

namespace KacSecondMomentLimitSet

theorem unit_associated_equiv {Ω₁ Ω₂ : Type*} [Preorder Ω₁] [Preorder Ω₂]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω₁} {Q : Measure Ω₂}
    (e : Ω₁ ≃ᵐ Ω₂) (hMP : MeasurePreserving e P Q) (hMono : Monotone e)
    (hP : UnitAssociated P) : UnitAssociated Q := by
  intro f g hf hg hfRange hgRange hfMono hgMono
  have hSource := hP (fun x => f (e x)) (fun x => g (e x)) (hf.comp e.measurable) (hg.comp e.measurable)
    (fun x => hfRange (e x)) (fun x => hgRange (e x)) (hfMono.comp hMono) (hgMono.comp hMono)
  rw [hMP.integral_comp' f, hMP.integral_comp' g, hMP.integral_comp' (fun x => f x * g x)] at hSource
  exact hSource

set_option maxHeartbeats 4000000 in
theorem finite_product_unit_associated (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    UnitAssociated (Measure.pi (fun _ : Fin n => ν)) := by
  induction n with
  | zero =>
    intro f g hf hg hfRange hgRange hfMono hgMono
    let z : Fin 0 → ℝ := fun i => Fin.elim0 i
    have hfValue (x : Fin 0 → ℝ) : f x = f z := congrArg f (Subsingleton.elim x z)
    have hgValue (x : Fin 0 → ℝ) : g x = g z := congrArg g (Subsingleton.elim x z)
    have hFI : (∫ x, f x ∂Measure.pi (fun _ : Fin 0 => ν)) = f z := by
      calc
        _ = ∫ _x : Fin 0 → ℝ, f z ∂Measure.pi (fun _ : Fin 0 => ν) := integral_congr_ae (ae_of_all _ hfValue)
        _ = _ := by simp
    have hGI : (∫ x, g x ∂Measure.pi (fun _ : Fin 0 => ν)) = g z := by
      calc
        _ = ∫ _x : Fin 0 → ℝ, g z ∂Measure.pi (fun _ : Fin 0 => ν) := integral_congr_ae (ae_of_all _ hgValue)
        _ = _ := by simp
    have hFGI : (∫ x, f x * g x ∂Measure.pi (fun _ : Fin 0 => ν)) = f z * g z := by
      calc
        _ = ∫ _x : Fin 0 → ℝ, f z * g z ∂Measure.pi (fun _ : Fin 0 => ν) :=
          integral_congr_ae (ae_of_all _ (fun x => by rw [hfValue x, hgValue x]))
        _ = _ := by simp
    rw [hFI, hGI, hFGI]
  | succ n ih =>
    let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hMP : MeasurePreserving e (ν.prod (Measure.pi (fun _ : Fin n => ν)))
        (Measure.pi (fun _ : Fin (n + 1) => ν)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    have hApply (x : ℝ × (Fin n → ℝ)) : e x = Fin.cons x.1 x.2 := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
        Equiv.coe_fn_mk]
      rfl
    have hMono : Monotone e := by
      intro x y hxy i
      rw [hApply, hApply]
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hxy.1
      · simpa only [Fin.cons_succ] using hxy.2 j
    exact unit_associated_equiv e hMP hMono (unit_associated_prod ν (Measure.pi (fun _ : Fin n => ν))
      (real_unit_associated ν) ih)

end KacSecondMomentLimitSet
