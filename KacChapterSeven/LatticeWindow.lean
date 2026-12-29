import KacChapterSeven.NearbyMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def degreeWindow (w a b : ℝ) := Finset.Icc ⌈w*a⌉₊ ⌊w*b⌋₊
def siteWindow (w : ℝ) (l : ℕ) (a b : ℝ) := layerSites l (degreeWindow w a b)

theorem degreeWindow_mem {w a b : ℝ} (hw : 0 < w) (hb : 0 ≤ b) {j : ℕ} :
    j ∈ degreeWindow w a b ↔ (j:ℝ)/w ∈ Icc a b := by
  rw [degreeWindow,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity),
    mem_Icc,le_div_iff₀ hw,div_le_iff₀ hw,mul_comm a w,mul_comm b w]

theorem degreeWindow_lower {w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) :
    w*(b-a)-1 ≤ ((degreeWindow w a b).card:ℝ) := by
  rw [degreeWindow,Nat.card_Icc]
  have h : ⌊w*b⌋₊ + 1 ≤ ⌊w*b⌋₊ + 1 - ⌈w*a⌉₊ + ⌈w*a⌉₊ := by omega
  have ht := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add] at ht
  linarith only [ht,Nat.ceil_lt_add_one (show 0 ≤ w*a by positivity),Nat.lt_floor_add_one (w*b)]

theorem degreeWindow_upper {w a b : ℝ} (hw : 0 < w) (hab : a ≤ b) (hb : 0 ≤ b) :
    ((degreeWindow w a b).card:ℝ) ≤ w*(b-a)+1 := by
  rw [degreeWindow,Nat.card_Icc]
  by_cases h : ⌈w*a⌉₊ ≤ ⌊w*b⌋₊ + 1
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ w*b by positivity),Nat.le_ceil (w*a)]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  exact add_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hab)) zero_le_one

theorem siteWindow_mem {w a b : ℝ} (hw : 0 < w) (hb : 0 ≤ b) {l : ℕ} {p : MarkIndex} :
    p ∈ siteWindow w l a b ↔ p.1 = l ∧ (p.2:ℝ)/w ∈ Icc a b := by
  rw [siteWindow,layerSites_mem,degreeWindow_mem hw hb]

theorem siteWindow_mass {w a b : ℝ} {m : Path} {l : ℕ} (hw : 0 < w) (ha : 0 ≤ a)
    (hm : 0 < m l) (he : 2 ≤ w*(b-a)) :
    (b-a)/2*(w/m l) ≤ flagMass m (siteWindow w l a b) := by
  rw [siteWindow,layerSites_mass,←mul_div_assoc,div_le_div_iff_of_pos_right hm]
  linarith only [degreeWindow_lower (b:=b) hw ha,he]

end KacChapterSeven
