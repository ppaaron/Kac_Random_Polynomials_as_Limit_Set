import KacChapterSeven.EndSlice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def sideRoots (ξ : Path) (n : ℕ) (σ : ℝ) (U : Set ℝ) : ℝ :=
  realRootCount (kacPolynomial (fun i => σ^i*ξ i) n) U

def endExcess (n : ℕ) (σ ε : ℝ) :=
  {ξ : Path | ε*Real.log n < sideRoots ξ n σ (endRegions n)}

theorem end_excess_subset {n : ℕ} {ρ σ : ℝ} (hn : 3 ≤ n) (hr : 0 < ρ)
    (hh : 16 ≤ ρ*Real.log n) (hu : 3 ≤ Real.log (Real.log n)) (hs : |σ| = 1) :
    endExcess n σ (10^6*ρ) ⊆ originExcess n ρ ∪
      {ξ | 2*endpointHeight (rimRate ρ) n ≤
        realRootCount (kacPolynomial (fun i => σ^i*ξ i) n) (rim (rimRate ρ) n)} ∪
        sliceExcess (endIndices n ρ) n σ ρ := by
  intro ξ hx
  let P := kacPolynomial (fun i => σ^i*ξ i) n
  let I := endIndices n ρ
  let R := rim (rimRate ρ) n
  have h₀ := (realRootCount_mono P (end_regions_cover hn hr hh hu)).trans
    ((realRootCount_union_le _ _ _).trans (Nat.add_le_add (realRootCount_union_le _ _ _)
      (realRootCount_union_finset_le_sum P I annulusZone)))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr h₀
  push_cast at h₁
  by_contra! h
  have hc : (realRootCount P (coreZone n):ℝ) ≤ ρ*Real.log n :=
    le_of_not_gt fun he => h (Or.inl (Or.inl ⟨fun i => σ^i,by simp [abs_pow,hs],he⟩))
  have he : realRootCount P R < 2*endpointHeight (rimRate ρ) n :=
    lt_of_not_ge fun hh => h (Or.inl (Or.inr hh))
  have h₂ := Nat.cast_lt (α:=ℝ) |>.mpr he
  push_cast at h₂
  have ht : (∑ i ∈ I, (realRootCount P (annulusZone i):ℝ)) < ρ*Real.log n :=
    lt_of_not_ge fun h' => h (Or.inr h')
  have h₃ : (endpointHeight (rimRate ρ) n:ℝ) < 131072*ρ*Real.log n+1 :=
    Nat.ceil_lt_add_one (by unfold rimRate; linarith only [hh])
  change 10^6*ρ*Real.log n < (realRootCount P (endRegions n):ℝ) at hx
  unfold R at h₂
  linarith only [hh,h₁,h₂,h₃,hc,ht,hx]

end KacChapterSeven
