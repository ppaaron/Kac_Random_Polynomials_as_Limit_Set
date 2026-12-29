import KacChapterSeven.CostPool

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

open scoped Classical in
def thresholdCharge {Ω : Type} (R : Finset ℕ) (E : ℕ × ℕ → Set Ω) (z : Ω) (i : ℕ) :=
  (R.filter fun r => z ∈ E (i,r)).sup id

theorem thresholdCharge_ge {Ω : Type} {R : Finset ℕ} {E : ℕ × ℕ → Set Ω} {z : Ω}
    {i r : ℕ} (hr : r ∈ R) (hz : z ∈ E (i,r)) : r ≤ thresholdCharge R E z i := by
  classical
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨hr,hz⟩)

theorem ControlsThresholds.bound {Ω : Type} {G R : Finset ℕ} {E : ℕ × ℕ → Set Ω}
    {Y : Ω → ℝ} (h : ControlsThresholds G R Nat.cast E Y) (z : Ω) :
    (∑ i ∈ G, (thresholdCharge R E z i:ℝ)) ≤ Y z := by
  classical
  let q := thresholdCharge R E z
  let I := G.filter fun i => q i ≠ 0
  have hg : I ⊆ G := Finset.filter_subset _ _
  have hh (i) (hi : i ∈ I) : q i ∈ R ∧ z ∈ E (i,q i) := by
    let J := R.filter fun r => z ∈ E (i,r)
    have hj : J.Nonempty := by
      by_contra! hj
      apply (Finset.mem_filter.mp hi).2
      change J.sup id = 0
      simp [hj]
    obtain ⟨r,hr,he⟩ := Finset.exists_mem_eq_sup J hj id
    have hq : q i = r := he
    rw [hq]
    exact Finset.mem_filter.mp hr
  have he : (∑ i ∈ I, (q i:ℝ)) = ∑ i ∈ G, (q i:ℝ) := Finset.sum_subset hg
    (fun i hi hn => by
      have hz : q i = 0 := by_contradiction fun he => hn (Finset.mem_filter.mpr ⟨hi,he⟩)
      rw [hz,Nat.cast_zero])
  exact he.symm.trans_le (h z I hg q hh)

theorem groupCap_nat (m : Path) (L : ℝ) (M n i : ℕ) (x : Path) :
    ∃ r : ℕ, groupCap m L M n i x = r := by
  unfold groupCap groupCount sideRoots
  simp only [←Nat.cast_max,←Nat.cast_min]
  exact ⟨_,rfl⟩

end KacChapterSeven
