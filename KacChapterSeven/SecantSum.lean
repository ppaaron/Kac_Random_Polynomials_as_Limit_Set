import KacChapterSeven.SecantGrid

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

variable {G Q h : ℝ} {N : ℕ} {S : Finset ℝ} {l : ℝ → ℝ} {r : ℕ}
  {L Y a b : ℝ} {P : ℝ[X]}

theorem SecantGrid.flux (g : SecantGrid G Q h N) (m : PeakMesh S l r L Q Y a b)
    (hp : P.natDegree ≤ r) (hne : P ≠ 0) {i : ℕ} (hi : i ≤ N) :
    |gridFlux (peakLog S l L P) h i| ≤ 50*L*Y*h := by
  obtain ⟨hl,hr⟩ := g.bounds hi
  have hh := g.pos
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => L*(2*Y)*(5*h)) ?_).trans_eq (by simp; ring)
  intro j hj
  have hj' : (j:ℝ) ≤ 5 := by exact_mod_cast (Finset.mem_range.mp hj).le
  have hu := mul_le_mul_of_nonneg_right hj' hh.le
  have hu' : 0 ≤ (j:ℝ)*h := by positivity
  have hs : gridCenter h i+j*h ∈ Icc (1/3) Q := ⟨by linarith,by linarith⟩
  have ht : gridCenter h i+j*h-5*h ∈ Icc (1/3) Q := ⟨by linarith,by linarith⟩
  have hf := m.shift hp hne hs ht
  have hf' := m.shift hp hne ht hs
  rw [sub_sub_cancel,abs_of_pos (by positivity : 0 < 5*h)] at hf'
  rw [abs_sub_comm,sub_sub_cancel,abs_of_pos (by positivity : 0 < 5*h)] at hf
  exact abs_le.mpr ⟨by linarith only [hf'],hf⟩

theorem SecantGrid.curvature (g : SecantGrid G Q h N) (m : PeakMesh S l r L Q Y a b)
    (hp : P.natDegree ≤ r) (hne : P ≠ 0) :
    (∑ i ∈ Finset.range N, (secantCenter (peakLog S l L P) (gridCenter h i) h -
      peakLog S l L P (gridCenter h i))) ≤ 50*L*Y*h := by
  have hf := g.flux m hp hne (Nat.zero_le N)
  have hf' := g.flux m hp hne (le_refl N)
  have he := Finset.sum_range_sub (gridFlux (peakLog S l L P) h) N
  simp only [gridFlux_step,←Finset.mul_sum] at he
  linarith only [he,(abs_le.mp hf).1,(abs_le.mp hf').2]

def gridZeros (Z : Finset ℝ) (h : ℝ) (i : ℕ) :=
  Z.filter fun t => t ∈ Icc (gridCenter h i-h) (gridCenter h i+h)

theorem SecantGrid.cover_card (g : SecantGrid G Q h N) {Z : Finset ℝ}
    (hz : ∀ t ∈ Z, t ∈ Icc 1 G) :
    (Z.card:ℝ) ≤ ∑ i ∈ Finset.range N, ((gridZeros Z h i).card:ℝ) := by
  have he : Z ⊆ (Finset.range N).biUnion (gridZeros Z h) := by
    intro t ht
    obtain ⟨i,hi,hu⟩ := g.cell (hz t ht)
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨ht,hu⟩⟩
  rw [←Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card he).trans Finset.card_biUnion_le)

end KacChapterSeven
