import KacChapterSeven.ThresholdCharge

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def countThresholds (r₀ n : ℕ) := Finset.Icc r₀ (groupLevel n)

def GroupRule (m : Path) (L : ℝ) (M n i r₀ d u : ℕ) (f : ℝ) (x : Path)
    (E : ℕ × ℕ → Set GapWorld) (z : GapWorld) :=
  ∀ r ∈ countThresholds r₀ n, 10*d ≤ r → f < r → z ∉ E (i,r) →
    groupCount m L M n i x < r ∧ (r = r₀ →
      groupCount m L M n i x ≤ 1.002*M+12*d+2*u)

theorem GroupRule.bound {m : Path} {L : ℝ} {M n i r₀ d u : ℕ} {f : ℝ} {x : Path}
    {E : ℕ × ℕ → Set GapWorld} {z : GapWorld}
    (g : GroupRule m L M n i r₀ d u f x E z)
    (hf : 0 ≤ f) (hr : r₀ ≤ groupLevel n) :
    groupCap m L M n i x ≤ 1.002*M+12*d+2*u+f+thresholdCharge (countThresholds r₀ n) E z i := by
  obtain ⟨s,hs⟩ := groupCap_nat m L M n i x
  let r := max s r₀
  have ha : (s:ℝ) ≤ groupLevel n := hs.symm.trans_le (min_le_right _ _)
  have hb : r ∈ countThresholds r₀ n := Finset.mem_Icc.mpr
    ⟨le_max_right _ _,max_le (Nat.cast_le.mp ha) hr⟩
  have hsr : (s:ℝ) ≤ r := Nat.cast_le.mpr (le_max_left _ _)
  rw [hs]
  by_cases hd : 10*d ≤ r
  · by_cases hf' : f < r
    · by_cases hz : z ∈ E (i,r)
      · have hq := hsr.trans (Nat.cast_le.mpr (thresholdCharge_ge hb hz))
        exact hq.trans (le_add_of_nonneg_left (by positivity))
      obtain ⟨hg,hg'⟩ := g r hb hd hf' hz
      have hh : (s:ℝ) ≤ groupCount m L M n i x := hs.symm.trans_le (min_le_left _ _)
      have hl := Nat.cast_lt.mp (hh.trans_lt hg)
      have he : r = r₀ := max_eq_right (by change s < max s r₀ at hl; omega)
      exact (hh.trans (hg' he)).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (thresholdCharge (countThresholds r₀ n) E z i)])
    exact (hsr.trans (le_of_not_gt hf')).trans ((le_add_of_nonneg_left
      (by positivity)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hd' : (r:ℝ) ≤ 10*d := by exact_mod_cast (le_of_not_ge hd)
  apply (hsr.trans hd').trans
  linarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) u,
    Nat.cast_nonneg (α:=ℝ) (thresholdCharge (countThresholds r₀ n) E z i)]

end KacChapterSeven
