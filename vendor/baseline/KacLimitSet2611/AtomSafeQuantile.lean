import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Generalized inverse coupling on the open unit interval. The exact
law proof uses only right continuity and includes distributions with atoms. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def cdfQuantile (ν : Measure ℝ) (u : ℝ) : ℝ :=
  if u∈Ioo (0:ℝ) 1 then sInf {x | u ≤ cdf ν x} else 0

theorem cdfQuantile_le_iff {ν : Measure ℝ} {u x : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    cdfQuantile ν u≤x ↔ u≤cdf ν x := by
  let S := {y | u≤cdf ν y}
  have hS : S.Nonempty := by
    obtain ⟨z,hz⟩ := ((tendsto_cdf_atTop ν).eventually (eventually_gt_nhds hu.2)).exists
    exact ⟨z,hz.le⟩
  have hS' : BddBelow S := by
    obtain ⟨y,hy⟩ := ((tendsto_cdf_atBot ν).eventually (eventually_lt_nhds hu.1)).exists
    refine ⟨y,?_⟩
    intro z hz
    by_contra! hf
    exact (not_le_of_gt hy) (hz.trans (monotone_cdf ν hf.le))
  let q := sInf S
  have hq : u≤cdf ν q := by
    have hlim : Tendsto (cdf ν) (𝓝[>] q) (𝓝 (cdf ν q)) :=
      (cdf ν).right_continuous q |>.mono Ioi_subset_Ici_self
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt hS (show q<y from hy)
    exact hz.trans (monotone_cdf ν hzy.le)
  simp only [cdfQuantile,if_pos hu]
  change q≤x ↔ u≤cdf ν x
  exact ⟨fun hx => hq.trans (monotone_cdf ν hx),fun hx => csInf_le hS' hx⟩

theorem measurable_cdfQuantile (ν : Measure ℝ) : Measurable (cdfQuantile ν) := by
  apply measurable_of_Iic
  intro x
  let I := Ioo (0:ℝ) 1
  have he : (cdfQuantile ν)⁻¹' Iic x =
      (I∩Iic (cdf ν x)) ∪ (if (0:ℝ)≤x then Iᶜ else ∅) := by
    ext u
    by_cases hu : u∈I
    · simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,hu,true_and]
      rw [cdfQuantile_le_iff hu]
      by_cases hx : (0:ℝ)≤x <;> simp [hx,hu]
    · by_cases hx : (0:ℝ)≤x <;> simp [cdfQuantile,hu,hx,I] at *
  rw [he]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union (by split <;> simp [I])

noncomputable def openUnitUniform : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance isProbabilityMeasure_openUnitUniform : IsProbabilityMeasure openUnitUniform := by
  constructor
  simp [openUnitUniform,Measure.restrict_apply,Real.volume_Ioo]

theorem map_cdfQuantile_openUnitUniform (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    openUnitUniform.map (cdfQuantile ν)=ν := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_cdfQuantile ν) measurableSet_Iic,openUnitUniform,
    Measure.restrict_apply (measurableSet_Iic.preimage (measurable_cdfQuantile ν))]
  have he : (cdfQuantile ν)⁻¹' Iic x∩Ioo (0:ℝ) 1=Iic (cdf ν x)∩Ioo (0:ℝ) 1 := by
    ext u
    simpa only [mem_inter_iff,mem_preimage,mem_Iic] using
      and_congr_left (fun hu => cdfQuantile_le_iff (ν:=ν) (x:=x) hu)
  rw [he,←ofReal_cdf ν x]
  obtain h | h := (cdf_le_one ν x).lt_or_eq
  · have he' : Iic (cdf ν x)∩Ioo (0:ℝ) 1=Ioc 0 (cdf ν x) := by
      ext u
      exact ⟨fun hu => ⟨hu.2.1,hu.1⟩,fun hu => ⟨hu.2,hu.1,hu.2.trans_lt h⟩⟩
    rw [he',Real.volume_Ioc,sub_zero]
  · rw [h,inter_eq_right.mpr (fun u hu => hu.2.le),Real.volume_Ioo,sub_zero]

theorem cdfQuantile_bounds_of_cdf_distance
    {ν μ : Measure ℝ} {u δ : ℝ} (hδ : 0≤δ)
    (h₀ : 0<u-δ) (h₁ : u+δ<1)
    (h : ∀ x, |cdf ν x-cdf μ x|≤δ) :
    cdfQuantile ν (u-δ) ≤ cdfQuantile μ u ∧ cdfQuantile μ u ≤ cdfQuantile ν (u+δ) := by
  have hU : u∈Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hL : u-δ∈Ioo (0:ℝ) 1 := ⟨h₀,by linarith⟩
  have hR : u+δ∈Ioo (0:ℝ) 1 := ⟨by linarith,h₁⟩
  constructor
  · apply (cdfQuantile_le_iff hL).mpr
    have hA := (cdfQuantile_le_iff (ν:=μ) hU).mp (le_refl (cdfQuantile μ u))
    have hB := (abs_le.mp (h (cdfQuantile μ u))).1
    linarith only [hA,hB]
  · apply (cdfQuantile_le_iff hU).mpr
    have hA := (cdfQuantile_le_iff (ν:=ν) hR).mp (le_refl (cdfQuantile ν (u+δ)))
    have hB := (abs_le.mp (h (cdfQuantile ν (u+δ)))).2
    linarith only [hA,hB]

end KacLimitSet2611

