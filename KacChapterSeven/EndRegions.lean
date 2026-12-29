import KacChapterSeven.AnnulusCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def endRegions (n : ℕ) :=
  {x ∈ Icc (0:ℝ) 1 | (-Real.log x)*n ≤ 2*(Real.log n)^4 ∨
      1 ≤ 2*(-Real.log x)*(Real.log n)^12}

open scoped Classical in
def endIndices (n : ℕ) (ρ : ℝ) :=
  (Finset.range (rowDepth n)).filter fun k => inAnnulusRange n k ρ ∧
    ((n:ℝ) ≤ 2*(Real.log n)^4*2^k ∨ (2:ℝ)^k ≤ 4*(Real.log n)^12)

theorem annulus_cover {n : ℕ} {ρ x : ℝ} (hn : 3 ≤ n) (hr : 0 < ρ)
    (hh : 16 ≤ ρ*Real.log n) (hu : 3 ≤ Real.log (Real.log n))
    (hx : x ∈ Icc (0:ℝ) 1) (hc : x ∉ coreZone n) (he : x ∉ rim (rimRate ρ) n) :
    ∃ k : ℕ, inAnnulusRange n k ρ ∧ 1 ≤ (-Real.log x)*2^k ∧
      (-Real.log x)*2^k ≤ 2 ∧ x ∈ annulusZone k := by
  have hp : originRadius (Real.log (Real.log n)) < x :=
    lt_of_not_ge fun h => hc ⟨hx.1,h⟩
  have h₀ : 0 < x := (Real.exp_pos _).trans hp
  have hl : x < Real.exp (-(endpointTime (rimRate ρ) n/1024)) :=
    lt_of_not_ge fun h => he ⟨h,hx.2⟩
  have hw : endpointTime (rimRate ρ) n/1024 < -Real.log x := by
    linarith only [(Real.log_lt_iff_lt_exp h₀).mpr hl]
  have hw' : -Real.log x ≤ 3*originWidth (Real.log (Real.log n)) := by
    linarith only [(Real.lt_log_iff_exp_lt h₀).mpr hp]
  have ht : 0 ≤ endpointTime (rimRate ρ) n := by unfold endpointTime; positivity
  obtain ⟨k,hk,hk',h₁,h₂⟩ := annulus_geometry hu (by linarith only [hw,ht] : 0 < -Real.log x) hw'
  refine ⟨k,⟨hk,hk',annulus_fits hn hr hh hw.le h₂⟩,h₁,h₂,-Real.log x,⟨?_,?_⟩,?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr h₁
  · exact (le_div_iff₀ (by positivity)).mpr h₂
  · simp only [neg_neg,Real.exp_log h₀]

theorem end_regions_cover {n : ℕ} {ρ : ℝ} (hn : 3 ≤ n) (hr : 0 < ρ)
    (hh : 16 ≤ ρ*Real.log n) (hu : 3 ≤ Real.log (Real.log n)) :
    endRegions n ⊆ coreZone n ∪ rim (rimRate ρ) n ∪ ⋃ k ∈ endIndices n ρ, annulusZone k := by
  classical
  rintro x ⟨hx,h⟩
  by_cases hc : x ∈ coreZone n
  · exact Or.inl (Or.inl hc)
  by_cases he : x ∈ rim (rimRate ρ) n
  · exact Or.inl (Or.inr he)
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := annulus_cover hn hr hh hu hx hc he
  have hm := (mem_annulusFamily hr hn (false,k)).mpr hk
  refine Or.inr (mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr
    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2,hk,?_⟩,h₃⟩)
  rcases h with h | h
  · left
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^k)]
  · right
    linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (Real.log n)^12),
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^k)]

end KacChapterSeven
