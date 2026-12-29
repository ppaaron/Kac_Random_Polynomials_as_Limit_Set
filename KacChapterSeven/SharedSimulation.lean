import KacChapterSeven.SimulationLower

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem mass_smul_mono {x y : ℝ} (h : x ≤ y) (ν : Measure ℝ) :
    ENNReal.ofReal x • ν ≤ ENNReal.ofReal y • ν := by
  intro B
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

theorem mass_smul_real {x : ℝ} (hx : 0 ≤ x) (ν : Measure ℝ) (B : Set ℝ) :
    (ENNReal.ofReal x • ν).real B = x*ν.real B := by
  rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hx]
  rfl

theorem shared_simulation {a w r p : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hl : 1-w-r ≤ p) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdom : ENNReal.ofReal p • ν + markPart w a ≤ outwardY) :
    SharedMass (simulated w shift ν) outwardLaw (r+w^2+clockCut w a) := by
  let q := min p (1-w)
  have hq : 0 ≤ q := le_min hp (sub_nonneg.mpr hw')
  have hl' : 1-w-r ≤ q := le_min hl (sub_le_self _ hr)
  let ρ := ENNReal.ofReal q • ν + ENNReal.ofReal (1-w) • markPart w a
  have h₁ : ρ ≤ simulated w 0 ν :=
    (add_le_add (mass_smul_mono (min_le_right _ _) ν) le_rfl).trans
      (simulation_lower hw hw' ha ν)
  have h₂ : ρ ≤ outwardY := by
    have ht := mass_smul_mono (sub_le_self 1 hw.le) (markPart w a)
    rw [ENNReal.ofReal_one,one_smul] at ht
    exact (add_le_add (mass_smul_mono (min_le_left _ _) ν) ht).trans hdom
  have hm : Measurable (fun x : ℝ => x-shift) := by fun_prop
  refine ⟨ρ.map (fun x => x-shift),(Measure.map_mono h₁ hm).trans_eq
    (simulated_shift _ _ _),Measure.map_mono h₂ hm,?_⟩
  rw [measureReal_def,Measure.map_apply hm MeasurableSet.univ,preimage_univ,←measureReal_def]
  unfold ρ
  rw [measureReal_add_apply,mass_smul_real hq,mass_smul_real (sub_nonneg.mpr hw'),
    probReal_univ,markPart_total hw ha]
  linarith only [hl',mul_pos hw (clockCut_bounds hw ha).1]

end KacChapterSeven
