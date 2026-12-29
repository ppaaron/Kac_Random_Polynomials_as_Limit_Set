import KacLimitSet2611.AtomSafeQuantile
import Mathlib

/-! A lower local slope of the target CDF turns a Kolmogorov bound into
a quantitative pointwise quantile coupling on the central interval. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem cdf_cdfQuantile_eq_of_continuous {ν : Measure ℝ}
    (hν : Continuous (cdf ν : ℝ → ℝ)) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    cdf ν (cdfQuantile ν u)=u := by
  let q := cdfQuantile ν u
  have h₁ : u≤cdf ν q := (cdfQuantile_le_iff hu).mp le_rfl
  apply le_antisymm _ h₁
  have hlim : Tendsto (cdf ν) (𝓝[<] q) (𝓝 (cdf ν q)) :=
    (hν.continuousAt (x:=q)).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y < q := hy
  have hn : ¬u≤cdf ν y := fun h => (not_le_of_gt hy') ((cdfQuantile_le_iff hu).mpr h)
  exact le_of_not_ge hn

theorem abs_cdfQuantile_sub_le_of_central_slope
    {ν G : Measure ℝ} (hG : Continuous (cdf G : ℝ → ℝ))
    {u δ s R : ℝ} (hu : u∈Ioo (0:ℝ) 1)
    (hδ : 0 < δ) (hs : 0 < s) (hδs : 2*δ ≤ s)
    (hGap : ∀ x, |cdf ν x-cdf G x|≤δ)
    (hSlope : ∀ x∈Icc (-R-1) (R+1),∀ y∈Icc (-R-1) (R+1),x ≤ y →
      s*(y-x)≤cdf G y-cdf G x)
    (hCent : cdfQuantile G u∈Icc (-R) R) :
    |cdfQuantile ν u-cdfQuantile G u|≤2*δ/s := by
  let z := cdfQuantile G u
  let h := 2*δ/s
  have hz : cdf G z=u := cdf_cdfQuantile_eq_of_continuous hG hu
  have hh : 0 < h := div_pos (by positivity) hs
  have hh₁ : h ≤ 1 := (div_le_one hs).mpr hδs
  have hh₂ : s*h=2*δ := by unfold h; field_simp [hs.ne']
  have hMin : z-h∈Icc (-R-1) (R+1) := ⟨by linarith only [hCent.1,hh₁],by linarith only [hCent.2,hh]⟩
  have hMid : z∈Icc (-R-1) (R+1) := ⟨by linarith only [hCent.1],by linarith only [hCent.2]⟩
  have hMax : z+h∈Icc (-R-1) (R+1) := ⟨by linarith only [hCent.1,hh],by linarith only [hCent.2,hh₁]⟩
  have hUp := hSlope z hMid (z+h) hMax (by linarith only [hh])
  rw [hz,show z+h-z=h by ring,hh₂] at hUp
  have hPlus : u≤cdf ν (z+h) := by
    have h := (abs_le.mp (hGap (z+h))).1
    linarith only [hUp,h,hδ]
  have hLo := hSlope (z-h) hMin z hMid (by linarith only [hh])
  rw [hz,show z-(z-h)=h by ring,hh₂] at hLo
  have hMinus : cdf ν (z-h)<u := by
    have h := (abs_le.mp (hGap (z-h))).2
    linarith only [hLo,h,hδ]
  have h₁ := (cdfQuantile_le_iff hu).mpr hPlus
  have h₂ : z-h<cdfQuantile ν u :=
    lt_of_not_ge (fun h => (not_le_of_gt hMinus) ((cdfQuantile_le_iff hu).mp h))
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end KacLimitSet2611

