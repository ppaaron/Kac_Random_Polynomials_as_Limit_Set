import KacChapterSeven.BandFlips

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def slots (L γ h : ℝ) (k : ℕ) := ⌊(2*(L-γ)/h)*width k⌋₊
def sites (L γ h : ℝ) (k : ℕ) : Path := fun j => lowerSite L γ k + j*h
def bothSides (S : Finset ℕ) (a : ℝ) (t : Path) (J : ℕ) (w : Path) :=
  tally S a t J w + tally S a (-t) J w

def gapTally (L γ h a : ℝ) (m b : Path) (k : ℕ) (w : MarkTable) :=
  bothSides (band L γ k) a (sites L γ h k) (slots L γ h k) (gapPath m b k w)

theorem site_range {L γ h : ℝ} (hg : γ < L) (hh : 0 < h) {k j : ℕ}
    (hj : j ≤ slots L γ h k) :
    sites L γ h k j ∈ Icc (lowerSite L γ k) (upperSite L γ k) := by
  have hu : (j:ℝ) ≤ 2*(L-γ)/h*width k :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by have := width_pos k; have := sub_pos.mpr hg; positivity))
  rw [site_length]
  unfold sites
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_right ?_ _⟩
  exact (mul_le_mul_of_nonneg_right hu hh.le).trans_eq (by field_simp)

theorem sites_increasing (L γ : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    StrictMono (sites L γ h k) := by
  intro i j hij
  unfold sites
  gcongr

theorem sites_step (L γ h : ℝ) (k j : ℕ) :
    sites L γ h k (j+1) = sites L γ h k j + h := by
  unfold sites
  push_cast
  ring

theorem both_meas (S : Finset ℕ) (a : ℝ) (t : Path) (J : ℕ) :
    Measurable (bothSides S a t J) :=
  (tally_meas _ _ _ _).add (tally_meas _ _ _ _)

theorem gapTally_meas {m : Path} (hm : ∀ i, 2 ≤ m i) (L γ h a : ℝ) (b : Path) (k : ℕ) :
    Measurable (gapTally L γ h a m b k) :=
  (both_meas _ _ _ _).comp (gapPath_preserving hm b k).measurable

theorem gapTally_indep {m : Path} (hm : ∀ i, 2 ≤ m i) {L γ : ℝ} (hL : 30 ≤ L)
    (hg : 0 < γ) (h a : ℝ) (b : Path) :
    iIndepFun (gapTally L γ h a m b) (tableLaw m) := by
  apply independent_band_functions hm (band_disjoint hL hg) (gapTally_meas hm _ _ _ _ _)
  intro k x y he
  have hx : ∀ j ∈ band L γ k, gapPath m b k x j = gapPath m b k y j :=
    fun j hj => by simp only [gapPath,he j hj]
  exact congrArg₂ (· + ·) (tally_local _ _ _ hx) (tally_local _ _ _ hx)

theorem gapTally_bounds {L γ h : ℝ} (hg : γ < L) (hh : 0 < h) (a : ℝ)
    (m b : Path) (k : ℕ) (w : MarkTable) :
    gapTally L γ h a m b k w ∈ Icc (0:ℝ) (2*(2*(L-γ)/h)*width k) := by
  have ht (t : Path) := tally_bounds (band L γ k) a t (slots L γ h k) (gapPath m b k w)
  have hs := Nat.floor_le (show 0 ≤ 2*(L-γ)/h*width k by have := width_pos k; have := sub_pos.mpr hg; positivity)
  unfold gapTally bothSides
  refine ⟨add_nonneg (ht _).1 (ht _).1, (add_le_add (ht _).2 (ht _).2).trans ?_⟩
  unfold slots
  linarith only [hs]

end KacChapterSeven
