import Mathlib

set_option autoImplicit false

/-! Explicit finite grids inside closed complex rectangles, with a
quantitative cardinality and no compactness-dependent hidden constants. -/

open Set Finset

namespace KacFiniteMomentLimitSet

noncomputable def realIntervalGridPoint (a b δ : ℝ) (i : ℕ) : ℝ := min b (a + (i : ℝ) * δ)

theorem realIntervalGridPoint_mem {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) (i : ℕ) :
    realIntervalGridPoint a b δ i ∈ Icc a b := by
  unfold realIntervalGridPoint
  exact ⟨le_min hab (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hδ)), min_le_left _ _⟩

theorem realIntervalGridPoint_cover {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc a b) :
    ∃ i ≤ ⌈(b - a) / δ⌉₊, |x - realIntervalGridPoint a b δ i| ≤ δ := by
  let i := ⌊(x - a) / δ⌋₊
  have hNonneg : 0 ≤ (x - a) / δ := div_nonneg (sub_nonneg.mpr hx.1) hδ.le
  have hLower : (i : ℝ) * δ ≤ x - a := (le_div_iff₀ hδ).mp (Nat.floor_le hNonneg)
  have hUpper : x - a < ((i : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x - a) / δ))
  have hIndex : i ≤ ⌈(b - a) / δ⌉₊ := Nat.floor_le_of_le
    ((div_le_div_of_nonneg_right (sub_le_sub_right hx.2 a) hδ.le).trans (Nat.le_ceil _))
  refine ⟨i, hIndex, ?_⟩
  rw [realIntervalGridPoint, min_eq_right (by linarith only [hLower, hx.2]),
    abs_of_nonneg (by linarith only [hLower])]
  linarith only [hUpper]

noncomputable def complexRectangleGrid (a b h δ : ℝ) : Finset ℂ := by
  classical
  exact ((range (⌈(b - a) / δ⌉₊ + 1)).product (range (⌈(2 * h) / δ⌉₊ + 1))).image
    (fun ij => (realIntervalGridPoint a b δ ij.1 : ℂ) + (realIntervalGridPoint (-h) h δ ij.2 : ℂ) * Complex.I)

theorem complexRectangleGrid_card (a b h δ : ℝ) :
    (complexRectangleGrid a b h δ).card ≤ (⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) := by
  classical
  unfold complexRectangleGrid
  exact card_image_le.trans_eq (by simp)

theorem complexRectangleGrid_mem {a b h δ : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : z ∈ complexRectangleGrid a b h δ) :
    z.re ∈ Icc a b ∧ |z.im| ≤ h := by
  classical
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hz
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, sub_zero, add_zero, zero_add]
  exact ⟨realIntervalGridPoint_mem hab hδ i,
    abs_le.mpr (realIntervalGridPoint_mem (by linarith only [hh] : -h ≤ h) hδ j)⟩

theorem complexRectangleGrid_cover {a b h δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z.re ∈ Icc a b ∧ |z.im| ≤ h) :
    ∃ w ∈ complexRectangleGrid a b h δ, ‖z - w‖ ≤ 2 * δ := by
  classical
  obtain ⟨i, hi, hx⟩ := realIntervalGridPoint_cover hδ hz.1
  obtain ⟨j, hj, hy⟩ := realIntervalGridPoint_cover hδ (abs_le.mp hz.2)
  have hWidth : h - -h = 2 * h := by ring
  rw [hWidth] at hj
  let w : ℂ := (realIntervalGridPoint a b δ i : ℂ) + (realIntervalGridPoint (-h) h δ j : ℂ) * Complex.I
  refine ⟨w, ?_, ?_⟩
  · exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, rfl⟩
  · have h := Complex.norm_le_abs_re_add_abs_im (z - w)
    simp only [w, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add] at h
    exact h.trans (by linarith only [hx, hy])

end KacFiniteMomentLimitSet
