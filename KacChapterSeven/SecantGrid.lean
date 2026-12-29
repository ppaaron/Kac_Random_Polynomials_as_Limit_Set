import KacChapterSeven.LocalPeakValue

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def gridCenter (h : ℝ) (i : ℕ) := 1+(i:ℝ)*h

def testCenters (h : ℝ) (N : ℕ) := (Finset.range N).image (gridCenter h)

def gridFlux (v : ℝ → ℝ) (h : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range 5, (v (gridCenter h i+j*h) - v (gridCenter h i+j*h-5*h))

structure SecantGrid (G Q h : ℝ) (N : ℕ) : Prop where
  pos : 0 < h
  small : h ≤ 1/10
  cover : G ≤ N*h
  upper : 1+N*h+5*h ≤ Q

variable {G Q h : ℝ} {N : ℕ}

theorem SecantGrid.bounds (g : SecantGrid G Q h N) {i : ℕ} (hi : i ≤ N) :
    1/3 ≤ gridCenter h i - 5*h ∧ gridCenter h i + 5*h ≤ Q := by
  have hh := g.pos
  unfold gridCenter
  constructor
  · linarith [g.small,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hh.le]
  linarith [g.upper,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le]

theorem SecantGrid.mem (g : SecantGrid G Q h N) {s : ℝ} (hs : s ∈ testCenters h N) :
    s-5*h ∈ Icc (1/3) Q ∧ s ∈ Icc (1/3) Q ∧ s+5*h ∈ Icc (1/3) Q := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hl,hr⟩ := g.bounds (Finset.mem_range.mp hi).le
  exact ⟨⟨hl,by linarith [g.pos]⟩,⟨by linarith [g.pos],by linarith [g.pos]⟩,
    ⟨by linarith [g.pos],hr⟩⟩

theorem SecantGrid.cell (g : SecantGrid G Q h N) {t : ℝ} (ht : t ∈ Icc 1 G) :
    ∃ i ∈ Finset.range N, t ∈ Icc (gridCenter h i-h) (gridCenter h i+h) := by
  have hh := g.pos
  have hp := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  refine ⟨⌊(t-1)/h⌋₊,Finset.mem_range.mpr ((Nat.floor_lt hp).mpr
    ((div_lt_iff₀ hh).mpr (by linarith [g.cover,ht.2]))),?_⟩
  unfold gridCenter
  exact ⟨by linarith [(le_div_iff₀ hh).mp (Nat.floor_le hp)],
    by linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((t-1)/h))]⟩

theorem gridFlux_step (v : ℝ → ℝ) (h : ℝ) (i : ℕ) :
    gridFlux v h (i+1) - gridFlux v h i =
      2*(secantCenter v (gridCenter h i) h - v (gridCenter h i)) := by
  let f (j : ℕ) := v (gridCenter h i+j*h) - v (gridCenter h i+j*h-5*h)
  have hh : gridFlux v h (i+1) = ∑ j ∈ Finset.range 5, f (j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [show gridCenter h (i+1)+j*h = gridCenter h i+((↑(j+1):ℝ))*h by
      unfold gridCenter; push_cast; ring]
  rw [hh,show gridFlux v h i = ∑ j ∈ Finset.range 5, f j from rfl,
    ←Finset.sum_sub_distrib,Finset.sum_range_sub]
  unfold f secantCenter
  push_cast
  rw [add_sub_cancel_right,zero_mul,add_zero]
  ring

end KacChapterSeven
