import KacChapterSeven.MarkSeparation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def uniformMark (a : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (1:ℝ) 2)).map (fun x => a*x)

theorem uniformMark_prob (a : ℝ) : IsProbabilityMeasure (uniformMark a) := by
  constructor
  rw [uniformMark,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

theorem scaled_mark {m : ℝ} (b c : ℝ) :
    ((markLaw m).map (marked b)).map (fun x => c*x) =
      ENNReal.ofReal (1/m) • uniformMark (c*b) +
      ENNReal.ofReal (1-1/m) • Measure.dirac 0 := by
  let P := volume.restrict (Icc (1:ℝ) 2)
  have hu : P univ = 1 := by unfold P; rw [Measure.restrict_apply_univ,Real.volume_Icc]; norm_num
  have hf : Measurable (fun z => c * marked b z) := by unfold marked; fun_prop
  have h0 : P.map ((fun z => c * marked b z) ∘ Prod.mk 0) = Measure.dirac 0 := by
    simp only [Function.comp_def,marked,mul_zero,zero_mul,Measure.map_const,hu,one_smul]
  have h1 : P.map ((fun z => c * marked b z) ∘ Prod.mk 1) = uniformMark (c*b) := by
    simp only [Function.comp_def,marked,one_mul,mul_assoc,uniformMark,P]
  rw [Measure.map_map (by fun_prop) (by unfold marked; fun_prop)]
  change (markLaw m).map (fun z => c * marked b z) = _
  haveI : IsFiniteMeasure (ENNReal.ofReal (1/m) • Measure.dirac (1:ℝ)) := by
    constructor
    simp [Measure.smul_apply]
  haveI : IsFiniteMeasure (ENNReal.ofReal (1-1/m) • Measure.dirac (0:ℝ)) := by
    constructor
    simp [Measure.smul_apply]
  rw [markLaw,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.dirac_prod,Measure.dirac_prod,Measure.map_add _ _ hf,Measure.map_smul,Measure.map_smul,
    Measure.map_map hf (by fun_prop),Measure.map_map hf (by fun_prop)]
  exact congrArg₂ (· + ·) (congrArg (fun μ : Measure ℝ => ENNReal.ofReal (1/m) • μ) h1)
    (congrArg (fun μ : Measure ℝ => ENNReal.ofReal (1-1/m) • μ) h0)

def ShortMass (μ : Measure ℝ) (r p : ℝ) :=
  ∀ z : ℝ, μ (Icc (z-r) (z+r)) ≤ ENNReal.ofReal p

theorem short_conv {μ : Measure ℝ} [IsProbabilityMeasure μ] {r p : ℝ}
    (h : ShortMass μ r p) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ShortMass (Measure.conv μ ν) r p := by
  intro z
  have hm : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := by fun_prop
  rw [Measure.conv,Measure.map_apply hm measurableSet_Icc,
      Measure.prod_apply_symm (measurableSet_Icc.preimage hm)]
  refine le_trans (b := ∫⁻ _ : ℝ, ENNReal.ofReal p ∂ν) (lintegral_mono ?_) (by simp)
  intro y
  apply le_trans _ (h (z-y))
  apply measure_mono
  intro x hx
  change z-r ≤ x+y ∧ x+y ≤ z+r at hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem uniform_short_mass {a r p : ℝ} (ha : 0 < |a|) (hp : 2*r ≤ |a| * p) :
    ShortMass (uniformMark a) r p := by
  intro z
  let J := Icc (z/a-r/|a|) (z/a+r/|a|)
  have hs : (fun x => a*x) ⁻¹' Icc (z-r) (z+r) ⊆ J := by
    intro x hx
    have hv : |a*x-z| ≤ r := abs_le.mpr ⟨by linarith [show z-r ≤ a*x from hx.1],
      by linarith [show a*x ≤ z+r from hx.2]⟩
    have he : x-z/a = (a*x-z)/a := by field_simp [abs_pos.mp ha]
    have h : |x-z/a| ≤ r/|a| := by
      rw [he,abs_div]
      exact div_le_div_of_nonneg_right hv ha.le
    exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
  rw [uniformMark,Measure.map_apply (by fun_prop) measurableSet_Icc]
  apply (Measure.restrict_apply_le _ _).trans
  apply (measure_mono hs).trans
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  rw [show z/a+r/|a|-(z/a-r/|a|) = 2*r/|a| by ring]
  exact (div_le_iff₀ ha).mpr (by linarith)

end KacChapterSeven
