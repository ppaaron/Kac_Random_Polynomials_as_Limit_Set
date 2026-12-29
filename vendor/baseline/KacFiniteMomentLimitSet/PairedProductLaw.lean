import Mathlib

set_option autoImplicit false

/-! Pairing two independent product paths preserves the coordinatewise
product law. This is a whole-array statement, with arbitrary index type. -/

open MeasureTheory Set

namespace KacFiniteMomentLimitSet

theorem measurePreserving_pair_product_paths {ι : Type*}
    (ν ρ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => fun i => (z.1 i, z.2 i))
      ((Measure.infinitePi (fun _ : ι => ν)).prod (Measure.infinitePi (fun _ : ι => ρ)))
      (Measure.infinitePi (fun _ : ι => ν.prod ρ)) := by
  let κ (j : Fin 2) : Measure ℝ := if j = 0 then ν else ρ
  letI : ∀ j, IsProbabilityMeasure (κ j) := by intro j; dsimp [κ]; split <;> infer_instance
  let A := Measure.infinitePi (fun j : Fin 2 => Measure.infinitePi (fun _ : ι => κ j))
  let B := Measure.infinitePi (fun p : Fin 2 × ι => κ p.1)
  let C := Measure.infinitePi (fun p : ι × Fin 2 => κ p.2)
  let D := Measure.infinitePi (fun _ : ι => Measure.infinitePi κ)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ι → ℝ)
  have hOuter : MeasurePreserving e A
      ((Measure.infinitePi (fun _ : ι => ν)).prod (Measure.infinitePi (fun _ : ι => ρ))) := by
    have h := measurePreserving_piFinTwo (fun j : Fin 2 => Measure.infinitePi (fun _ : ι => κ j))
    simpa only [A, Measure.infinitePi_eq_pi, κ, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide,
      if_neg, e] using h
  have hUncurry : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ι ℝ).symm A B :=
    ⟨(MeasurableEquiv.curry (Fin 2) ι ℝ).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun j : Fin 2 => fun _ : ι => κ j)⟩
  have hSwap : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ι × Fin 2 => ℝ) (Equiv.prodComm (Fin 2) ι)) B C :=
    ⟨(MeasurableEquiv.piCongrLeft (fun _ : ι × Fin 2 => ℝ) (Equiv.prodComm (Fin 2) ι)).measurable,
      Measure.infinitePi_map_piCongrLeft (fun p : ι × Fin 2 => κ p.2) (Equiv.prodComm (Fin 2) ι)⟩
  have hCurry : MeasurePreserving (MeasurableEquiv.curry ι (Fin 2) ℝ) C D :=
    ⟨(MeasurableEquiv.curry ι (Fin 2) ℝ).measurable,
      Measure.infinitePi_map_curry (fun _ : ι => κ)⟩
  have hInside : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
      (Measure.infinitePi κ) (ν.prod ρ) := by
    have h := measurePreserving_piFinTwo κ
    simpa only [Measure.infinitePi_eq_pi, κ, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide,
      if_neg] using h
  have hRows : MeasurePreserving
      (fun z : ι → Fin 2 → ℝ => fun i => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) (z i))
      D (Measure.infinitePi (fun _ : ι => ν.prod ρ)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show D = Measure.infinitePi (fun _ : ι => Measure.infinitePi κ) from rfl,
      Measure.infinitePi_map_pi _ (fun _ => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).measurable)]
    simp_rw [hInside.map_eq]
  convert hRows.comp (hCurry.comp (hSwap.comp (hUncurry.comp (MeasurePreserving.symm e hOuter)))) using 1

end KacFiniteMomentLimitSet
