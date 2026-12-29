import KacFiniteMomentLimitSet.FiniteComplexGrid
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Set Finset KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

noncomputable def realTubeDiskGrid (a b : ℝ) : Finset ℝ := by
  classical
  exact (range (⌈(b-a)/(1/16 : ℝ)⌉₊+1)).image (realIntervalGridPoint a b (1/16))

theorem real_tube_disk_grid_mem {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ realTubeDiskGrid a b) :
    u ∈ Icc a b := by
  classical
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact realIntervalGridPoint_mem hab (by norm_num) i

theorem real_tube_disk_grid_card (a b : ℝ) :
    (realTubeDiskGrid a b).card ≤ ⌈(b-a)/(1/16 : ℝ)⌉₊+1 := by
  classical
  exact card_image_le.trans_eq (card_range _)

theorem real_tube_disk_grid_cover {a b ρ : ℝ} (hρ : ρ ≤ 1/16) {z : ℂ}
    (hz : z ∈ closedRealTube a b ρ) :
    ∃ u ∈ realTubeDiskGrid a b, ‖z-(u : ℂ)‖ ≤ 1/8 := by
  classical
  obtain ⟨x,hx,hzx⟩ := hz
  obtain ⟨i,hi,hApprox⟩ := realIntervalGridPoint_cover (by norm_num : (0 : ℝ) < 1/16) hx
  refine ⟨realIntervalGridPoint a b (1/16) i,mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,?_⟩
  have hRe : ‖(x : ℂ)-(realIntervalGridPoint a b (1/16) i : ℂ)‖ ≤ 1/16 := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hApprox
  have hTri := norm_add_le (z-(x : ℂ)) ((x : ℂ)-(realIntervalGridPoint a b (1/16) i : ℂ))
  rw [sub_add_sub_cancel] at hTri
  linarith only [hTri,hzx,hRe,hρ]

end KacSecondMomentLimitSet
