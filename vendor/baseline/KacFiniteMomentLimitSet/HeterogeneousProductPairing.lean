import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace KacFiniteMomentLimitSet

theorem measurePreserving_pair_heterogeneous_product_paths {ι : Type*}
    (ν ρ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)] :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => fun i => (z.1 i, z.2 i))
      ((Measure.infinitePi ν).prod (Measure.infinitePi ρ))
      (Measure.infinitePi (fun i => (ν i).prod (ρ i))) := by
  let κ (j : Fin 2) (i : ι) : Measure ℝ := if j = 0 then ν i else ρ i
  letI : ∀ j i, IsProbabilityMeasure (κ j i) := by intro j i; dsimp only [κ]; split <;> infer_instance
  let A := Measure.infinitePi (fun j : Fin 2 => Measure.infinitePi (κ j))
  let B := Measure.infinitePi (fun p : Fin 2 × ι => κ p.1 p.2)
  let C := Measure.infinitePi (fun p : ι × Fin 2 => κ p.2 p.1)
  let D := Measure.infinitePi (fun i : ι => Measure.infinitePi (fun j => κ j i))
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ι → ℝ)
  have hOuter : MeasurePreserving e A ((Measure.infinitePi ν).prod (Measure.infinitePi ρ)) := by
    have h := measurePreserving_piFinTwo (fun j : Fin 2 => Measure.infinitePi (κ j))
    simpa only [A, Measure.infinitePi_eq_pi, κ, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_neg, e] using h
  have hUncurry : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ι ℝ).symm A B :=
    ⟨(MeasurableEquiv.curry (Fin 2) ι ℝ).symm.measurable,
      Measure.infinitePi_map_curry_symm κ⟩
  have hSwap : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ι × Fin 2 => ℝ) (Equiv.prodComm (Fin 2) ι)) B C :=
    ⟨(MeasurableEquiv.piCongrLeft (fun _ : ι × Fin 2 => ℝ) (Equiv.prodComm (Fin 2) ι)).measurable,
      Measure.infinitePi_map_piCongrLeft (fun p : ι × Fin 2 => κ p.2 p.1) (Equiv.prodComm (Fin 2) ι)⟩
  have hCurry : MeasurePreserving (MeasurableEquiv.curry ι (Fin 2) ℝ) C D :=
    ⟨(MeasurableEquiv.curry ι (Fin 2) ℝ).measurable,
      Measure.infinitePi_map_curry (fun i : ι => fun j : Fin 2 => κ j i)⟩
  have hInside (i : ι) : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
      (Measure.infinitePi (fun j => κ j i)) ((ν i).prod (ρ i)) := by
    have h := measurePreserving_piFinTwo (fun j => κ j i)
    simpa only [Measure.infinitePi_eq_pi, κ, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_neg] using h
  have hRows : MeasurePreserving
      (fun z : ι → Fin 2 → ℝ => fun i => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) (z i))
      D (Measure.infinitePi (fun i => (ν i).prod (ρ i))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show D = Measure.infinitePi (fun i : ι => Measure.infinitePi (fun j => κ j i)) from rfl,
      Measure.infinitePi_map_pi _ (fun _ => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).measurable)]
    simp_rw [(fun i => (hInside i).map_eq)]
  convert hRows.comp (hCurry.comp (hSwap.comp (hUncurry.comp (MeasurePreserving.symm e hOuter)))) using 1

end KacFiniteMomentLimitSet
