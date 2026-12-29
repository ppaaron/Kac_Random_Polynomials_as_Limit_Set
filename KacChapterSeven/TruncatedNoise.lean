import KacChapterSeven.IntervalNoise

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem IntervalNoise.transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {r p : ℝ}
    (h : IntervalNoise P X r p) (hx : Measurable X)
    {f : Ω' → Ω} (hf : MeasurePreserving f Q P) :
    IntervalNoise Q (X ∘ f) r p := by
  intro z
  rw [Set.preimage_comp,←Measure.map_apply hf.measurable
    (measurableSet_Icc.preimage hx),hf.map_eq]
  exact h z

theorem IntervalNoise.div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r p S : ℝ} (h : IntervalNoise P X r p) (hs : 0 < S) :
    IntervalNoise P (fun w => X w / S) (r/S) p := by
  intro z
  apply le_trans _ (h (z*S))
  apply measure_mono
  intro w hw
  simp only [mem_preimage,mem_Icc] at hw ⊢
  have h₁ := (le_div_iff₀ hs).mp hw.1
  have h₂ := (div_le_iff₀ hs).mp hw.2
  rw [sub_mul,div_mul_cancel₀ _ hs.ne'] at h₁
  rw [add_mul,div_mul_cancel₀ _ hs.ne'] at h₂
  exact ⟨h₁,h₂⟩

theorem noise_sum {m b : Path} (hm : ∀ i, 2 ≤ m i) {i r : ℕ} (hi : i < r) (hb : 0 < |b i|) :
    IntervalNoise (marks m) (fun z => ∑ j ∈ Finset.range r, Z b j z) (|b i|/4) (1/m i) := by
  letI := marks_prob hm
  have hx : IntervalNoise (marks m) (Z b i) (|b i|/4) (1/m i) :=
    (intervalNoise_marked (hm i) hb).transfer (by unfold marked; fun_prop) (marks_eval hm i)
  let s := (Finset.range r).erase i
  let Y := ∑ j ∈ s, Z b j
  have hy : Measurable Y := by
    rw [show Y = fun w => ∑ j ∈ s, Z b j w from funext fun w => Finset.sum_apply w s _]
    exact Finset.measurable_sum _ fun j _ => Z_meas b j
  have hind : IndepFun (Z b i) Y (marks m) :=
    ((Z_indep hm b).indepFun_finset_sum_of_notMem (Z_meas b) (Finset.notMem_erase _ _)).symm
  rw [show (fun z => ∑ j ∈ Finset.range r, Z b j z) = fun w => Z b i w + Y w by
    ext w
    rw [show Y w = ∑ j ∈ s, Z b j w from Finset.sum_apply w s _]
    exact (Finset.add_sum_erase _ (fun j => Z b j w) (Finset.mem_range.mpr hi)).symm]
  exact hx.shift (Z_meas b i) hy hind

theorem noise_truncated {m b : Path} (hm : ∀ i, 2 ≤ m i) {i r : ℕ} (hi : i < r)
    (hb : 0 < |b i|) :
    IntervalNoise (markSpaceLaw m) (truncatedCoeff b r) (|b i|/4) (1/m i) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  let X := fun z => ∑ j ∈ Finset.range r, Z b j z
  have hX : Measurable X := Finset.measurable_sum _ (fun j _ => Z_meas b j)
  have hx := (noise_sum hm hi hb).transfer hX
    (measurePreserving_snd (μ:=gaussianReal 0 1) (ν:=marks m))
  have hi' := indepFun_prod (μ:=gaussianReal 0 1) (ν:=marks m) measurable_id hX
  rw [show truncatedCoeff b r = fun w : MarkSpace => X w.2 + w.1 from funext (fun _ => add_comm _ _)]
  exact hx.shift (hX.comp measurable_snd) measurable_fst hi'.symm

end KacChapterSeven
