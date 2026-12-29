import KacChapterSeven.EarlyKernel
import KacFiniteMomentLimitSet.MicrocellFilterCharging

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

structure RowOffsets (m b a c : Path) (B : ℝ) (n : ℕ) : Prop where
  pos : 0 < B
  cost : ∀ j, 0 ≤ c j
  total : ∑ j ∈ Finset.range (n+1), c j ≤ B*Real.log n
  size : ∀ j, |a j| ≤ 2*scaleHeight m b j*Real.exp (c j)*c j

def earlyBudget (L A : ℝ) := (L+1)*advanceBound A

theorem earlyBudget_pos {L A : ℝ} (hL : 30 ≤ L) (hA : 0 ≤ A) : 0 < earlyBudget L A := by
  unfold earlyBudget advanceBound
  positivity

theorem early_offsets {m b : Path} {L A : ℝ} {w : MarkTable} {n : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A) (hv : validMarks (byLayer w))
    (ha : w ∉ advanceFailure m n A) (N : ℕ) :
    RowOffsets m b (earlyPart m b N w) (earlyPrice m L N w) (earlyBudget L A) n :=
  ⟨earlyBudget_pos hL hA,earlyPrice_nonneg hv m hL N,
    by rw [earlyBudget,mul_assoc]; exact earlyPrice_total hL ha _,
    early_envelope hp hL hv _⟩

def rowFilter (n : ℕ) (c : Path) (t h : ℝ) :=
  localHighKernelFilter (Finset.range (n+1)) c t h

theorem RowOffsets.remainder {m b a c : Path} {L B t σ : ℝ}
    {n h q : ℕ} {F : Finset ℕ} (ho : RowOffsets m b a c B n)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hσ : |σ| = 1) (hn : 3 ≤ n)
    (hh : 2048*(L+1)^2 ≤ h) (hc : 64*Real.log (256*B) ≤ h)
    (hl : 32*Real.log (Real.log n) ≤ h) (hk : LayerKernel (rowFilter n c t h) F t h q) :
    rowRemainder m b σ a (rowFilter n c t h) F t n h q := by
  intro x hx
  have hs := scaleSD_pos (all_scales hp (by linarith)) b t⁻¹
  let C := 4*((h:ℝ)+1)*Real.exp (-3*h/32)*scaleSD m b t⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=C*∑ j ∈ Finset.range (n+1), c j)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases he : j ∈ rowFilter n c t h
    · rw [filteredHighDerivativeKernel_zero_on_filter _ _ _ _ _ he,mul_zero,norm_zero]
      exact mul_nonneg hC (ho.cost j)
    have h' := localHighKernelFilter_unremoved (Finset.range (n+1)) c t h
      (Finset.mem_sdiff.mpr ⟨hj,he⟩)
    exact early_kernel_single hp hL hh hσ (ho.size j) (ho.cost j) h' hk hx.1
  · apply (mul_le_mul_of_nonneg_left ho.total hC).trans
    unfold C
    rw [mul_right_comm _ (scaleSD m b t⁻¹)]
    exact mul_le_mul_of_nonneg_right (early_absorb ho.pos
      (zero_lt_one.trans_le (row_depth hn).1) hc hl) hs.le

end KacChapterSeven
