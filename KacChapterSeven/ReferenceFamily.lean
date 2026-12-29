import KacChapterSeven.ReferenceTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem BadWindow.flags {m : Path} {R : Measure GapArray} {u v : ℕ}
    {E : Set MarkTable} {p : ℝ} (hp : 0 ≤ p) (h : FlagWindow u v E)
    (he : (tableLaw m).real E ≤ p^2) :
    BadWindow m R u v (Prod.snd ⁻¹' E) p :=
  ⟨hp,E,∅,by simp,h,he,LayerEvent.empty _ _ _ (sq_nonneg _)⟩

def referenceEvents (m : Path) (M r₀ : ℕ) (p : ℕ × ℕ) : Set GapWorld :=
  if referenceDepth M (p.2-1) ≤ nearbyDepth r₀ then
    Prod.snd ⁻¹' referenceFailure m M p.1 (p.2-1) else ∅

variable {m b : Path} {M n k i h r₀ : ℕ} {L : ℝ}

theorem reference_family (hp : InwardParameters L m b)
    (hM : GroupSizes M r₀) (hc : 1/(r₀:ℝ)^1000 ≤ refPoint M)
    (g : ∀ i ∈ groupTops L M n, ∃ k, GroupScale L n i k r₀) (R : Measure GapArray) :
    WindowFamily m R (groupTops L M n) (referenceRange r₀)
      (referenceDepth M) (referenceRate M) (referenceEvents m M r₀) := by
  intro i hi r hr
  obtain ⟨k,hk⟩ := g i hi
  have hv : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  obtain ⟨h,rfl⟩ : ∃ h, r = h+1 := ⟨r-1,by omega⟩
  simp only [referenceEvents,Nat.add_sub_cancel]
  split_ifs with hd
  · exact BadWindow.flags (Real.exp_pos _).le referenceFlag (reference_tail hp hk hM hc hd)
  exact ⟨(Real.exp_pos _).le,∅,∅,by simp,FlagWindow.empty _ _,
    by rw [measureReal_empty]; positivity,LayerEvent.empty _ _ _ (sq_nonneg _)⟩

def referenceCharge (m : Path) (M r₀ : ℕ) (z : GapWorld) (i : ℕ) :=
  thresholdCharge (referenceRange r₀) (referenceEvents m M r₀) z i

theorem referenceCharge_count {z : GapWorld} (hh : referenceCharge m M r₀ z i ≤ h)
    (hd : referenceDepth M h < nearbyDepth r₀) :
    2*h+2 < refCount m M i (referenceDepth M h) z.2 := by
  by_contra! he
  have hr : h+1 ∈ referenceRange r₀ := by
    unfold referenceDepth at hd
    apply Finset.mem_Icc.mpr
    omega
  have hu : z ∈ referenceEvents m M r₀ (i,h+1) := by
    simp only [referenceEvents,Nat.add_sub_cancel,if_pos hd.le]
    exact he
  exact (Nat.not_succ_le_self h) ((thresholdCharge_ge hr hu).trans hh)

end KacChapterSeven
