import KacChapterSeven.JointWindowCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {t C D : ℝ}

theorem ExponentialCost.enlarge (h : ExponentialCost μ X t C) (hc : C ≤ D) :
    ExponentialCost μ X t D := ⟨h.meas,h.nn,h.int,h.bound.trans (Real.exp_le_exp.mpr hc)⟩

theorem ExponentialCost.add (h : ExponentialCost μ X (2*t) C)
    (g : ExponentialCost μ Y (2*t) C) : ExponentialCost μ (fun z => X z+Y z) t C := by
  let F (z) := Real.exp (2*t*X z) + Real.exp (2*t*Y z)
  have hf : Integrable F μ := h.int.add g.int
  have hle (z) : Real.exp (t*(X z+Y z)) ≤ F z / 2 := by
    have h' := sq_nonneg (Real.exp (t*X z) - Real.exp (t*Y z))
    unfold F
    rw [mul_add,Real.exp_add,mul_assoc (2:ℝ),mul_assoc (2:ℝ),
      two_mul (t*X z),two_mul (t*Y z),Real.exp_add,Real.exp_add]
    linarith only [h']
  have hi : Integrable (fun z => Real.exp (t*(X z+Y z))) μ := by
    apply (hf.div_const (2:ℝ)).mono' (by
      exact (measurable_const.mul (h.meas.add g.meas)).exp.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle z)
  refine ⟨h.meas.add g.meas,fun z => add_nonneg (h.nn z) (g.nn z),hi,?_⟩
  have hh := integral_mono hi (hf.div_const (2:ℝ)) hle
  rw [integral_div] at hh
  unfold F at hh
  rw [integral_add h.int g.int] at hh
  have hx := h.bound
  have hy := g.bound
  unfold mgf at *
  linarith only [hh,hx,hy]

theorem ExponentialCost.pull {α : Type} [MeasurableSpace α] {ν : Measure α} {f : α → Ω}
    (h : ExponentialCost μ X t C) (hf : MeasurePreserving f ν μ) :
    ExponentialCost ν (X ∘ f) t C := by
  have hm : Measurable (fun z => Real.exp (t*X z)) := (measurable_const.mul h.meas).exp
  refine ⟨h.meas.comp hf.measurable,fun z => h.nn _,(hf.integrable_comp
    hm.aestronglyMeasurable).mpr h.int,?_⟩
  have hh := integral_map (μ:=ν) hf.measurable.aemeasurable
    (hm.stronglyMeasurable.aestronglyMeasurable (μ:=ν.map f))
  rw [hf.map_eq] at hh
  exact hh.symm.trans_le h.bound

theorem cluster_cost_pool {X₁ X₂ X₃ X₄ : Ω → ℝ} {L : ℝ} {n : ℕ}
    (h₁ : ExponentialCost μ X₁ 384 (3*(0.015*rho L*Real.log n)))
    (h₂ : ExponentialCost μ X₂ 384 (3*(0.015*rho L*Real.log n)))
    (h₃ : ExponentialCost μ X₃ 384 (3*(0.015*rho L*Real.log n)))
    (h₄ : ExponentialCost μ X₄ 384 (3*(0.015*rho L*Real.log n))) :
    ClusterCost μ (fun z => 32*((X₁ z+X₂ z)+(X₃ z+X₄ z))) L n := by
  rw [show (384:ℝ)=2*(2*(3*32)) by norm_num] at h₁ h₂ h₃ h₄
  have h := (h₁.add h₂).add (h₃.add h₄)
  refine ⟨measurable_const.mul h.meas,?_,?_⟩
  · simpa only [mul_assoc] using h.int
  simpa only [mgf,mul_assoc] using h.bound

end KacChapterSeven
