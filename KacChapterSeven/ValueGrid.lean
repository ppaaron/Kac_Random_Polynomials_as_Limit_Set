import KacChapterSeven.InwardDensity
import KacLimitSet2611.ZeroGrid
import KacLimitSet2611.TruncatedSeriesBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

/-- A double near-zero forces the value alone to be small on a coarser grid.
This uses the second derivative bound before taking a union over grid points. -/
theorem value_grid_of_small_jet {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {a x B δ : ℝ} {m : ℕ} (hx : x ∈ Icc a (a + 1)) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hmesh : B ≤ δ * ((m:ℝ)+1)^2)
    (hd : ∀ t ∈ Icc a (a+1), |deriv (deriv f) t| ≤ B)
    (hf₀ : |f x| ≤ δ) (hf₁ : |deriv f x| ≤ δ) :
    ∃ j, |f (unitGridPoint a m j)| ≤ 3*δ := by
  obtain ⟨j,hj⟩ := exists_unitGridPoint_near a m hx
  refine ⟨j,?_⟩
  let y := unitGridPoint a m j
  let t := 1 / ((m:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr (by simp)
  let D := Icc a (a+1) ∩ Icc (x-t) (x+t)
  have hxD : x ∈ D := ⟨hx,by constructor <;> linarith only [ht]⟩
  have hyD : y ∈ D := by
    have h : |y-x| ≤ t := by rwa [Real.norm_eq_abs] at hj
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact ⟨unitGridPoint_mem a m j,by constructor <;> linarith only [h₁,h₂]⟩
  have hdf := (ContDiff.deriv' (n := 1) hf).differentiable (by norm_num)
  have h1 (z : ℝ) (hz : z ∈ D) : ‖deriv f z‖ ≤ δ + B*t := by
    have he := (convex_Icc a (a+1)).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ => hdf _) (fun z hz => by rw [Real.norm_eq_abs]; exact hd z hz) hx hz.1
    have hdist : ‖z-x‖ ≤ t := by
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith only [hz.2.1,hz.2.2]
    have hh := he.trans (mul_le_mul_of_nonneg_left hdist hB)
    rw [Real.norm_eq_abs,abs_le] at hh
    rw [Real.norm_eq_abs,abs_le]
    rw [abs_le] at hf₁
    constructor <;> linarith only [hf₁.1,hf₁.2,hh.1,hh.2]
  have h2 := ((convex_Icc a (a+1)).inter (convex_Icc (x-t) (x+t))).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => hf.differentiable (by norm_num) _) h1 hxD hyD
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  have h4 : B*t^2 ≤ δ := by unfold t; rw [div_pow,one_pow,← mul_div_assoc,mul_one]; exact (div_le_iff₀ (by positivity)).mpr hmesh
  change |f y| ≤ _
  rw [Real.norm_eq_abs] at h3
  change |f y - f x| ≤ (δ + B*t)*t at h3
  nlinarith only [(abs_sub_abs_le_abs_sub (f y) (f x)).trans h3,h4,hf₀,mul_le_mul_of_nonneg_left ht' hδ]

end KacChapterSeven
