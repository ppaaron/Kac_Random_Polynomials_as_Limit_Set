import KacChapterSeven.LocalTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def IntervalNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (r p : ℝ) :=
  ∀ z : ℝ, P (X ⁻¹' Icc (z-r) (z+r)) ≤ ENNReal.ofReal (1-p)

theorem IntervalNoise.real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r p : ℝ} (h : IntervalNoise P X r p) (hx : Measurable X)
    (hp : p ≤ 1) (z : ℝ) : (P.map X).real (Icc (z-r) (z+r)) ≤ 1-p := by
  rw [measureReal_def,Measure.map_apply hx measurableSet_Icc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h z)).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hp))

theorem IntervalNoise.shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r p : ℝ} (h : IntervalNoise P X r p)
    (hx : Measurable X) (hy : Measurable Y) (hi : IndepFun X Y P) :
    IntervalNoise P (fun w => X w + Y w) r p := by
  intro z
  let B := (fun u : ℝ × ℝ => u.1+u.2) ⁻¹' Icc (z-r) (z+r)
  have hb : MeasurableSet B := measurableSet_Icc.preimage (measurable_fst.add measurable_snd)
  have he := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp hi
  letI := Measure.isProbabilityMeasure_map hx.aemeasurable (μ:=P)
  letI := Measure.isProbabilityMeasure_map hy.aemeasurable (μ:=P)
  change P ((fun w => (X w,Y w)) ⁻¹' B) ≤ _
  rw [←Measure.map_apply (hx.prodMk hy) hb,he,Measure.prod_apply_symm hb]
  apply le_trans (b:=∫⁻ _y, ENNReal.ofReal (1-p) ∂P.map Y)
  · apply lintegral_mono
    intro y
    have he' : (fun x => (x,y)) ⁻¹' B = Icc (z-y-r) (z-y+r) := by
      ext x
      simp only [B,mem_preimage,mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    dsimp only
    rw [he',Measure.map_apply hx measurableSet_Icc]
    exact h (z-y)
  · rw [lintegral_const,measure_univ,mul_one]

theorem intervalNoise_marked {m b : ℝ} (hm : 2 ≤ m) (hb : 0 < |b|) :
    IntervalNoise (markLaw m) (marked b) (|b|/4) (1/m) := by
  intro z
  letI := activation_prob hm
  letI := uniform_prob
  let B := marked b ⁻¹' Icc (z - |b|/4) (z + |b|/4)
  have hB : MeasurableSet B := measurableSet_Icc.preimage (show Measurable (marked b) by
    unfold marked; fun_prop)
  change ((activation m).prod intervalUniform) B ≤ _
  rw [Measure.prod_apply_symm hB]
  apply le_trans (b:=∫⁻ _u, ENNReal.ofReal (1-1/m) ∂intervalUniform)
  · apply lintegral_mono_ae
    have hu : ∀ᵐ u ∂intervalUniform, u ∈ Icc (1:ℝ) 2 := ae_restrict_mem measurableSet_Icc
    filter_upwards [hu] with u hu
    let S := (fun x => (x,u)) ⁻¹' B
    have hS : MeasurableSet S := hB.preimage (measurable_id.prodMk measurable_const)
    have hzero : 0 ∉ S ∨ 1 ∉ S := by
      by_contra! h
      simp only [S,B,mem_preimage,marked,mul_zero,zero_mul,mul_one,mem_Icc] at h
      have hv : |b*u| ≤ |b|/2 := abs_le.mpr
        ⟨by linarith only [h.1.2,h.2.1],by linarith only [h.1.1,h.2.2]⟩
      rw [abs_mul,abs_of_pos (by linarith [hu.1] : 0 < u)] at hv
      linarith only [hv,hb,mul_le_mul_of_nonneg_left hu.1 hb.le]
    change activation m S ≤ _
    have hhalf : 1/m ≤ 1-1/m := by
      have : 0 < m := by linarith
      field_simp
      linarith
    simp only [activation,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply' _ hS]
    rcases hzero with h | h
    · rw [indicator_of_notMem h,mul_zero,add_zero]
      by_cases hs : 1 ∈ S
      · simpa [hs] using ENNReal.ofReal_le_ofReal hhalf
      · simp [hs]
    · rw [indicator_of_notMem h,mul_zero,zero_add]
      by_cases hs : 0 ∈ S <;> simp [hs]
  · rw [lintegral_const,measure_univ,mul_one]

end KacChapterSeven
