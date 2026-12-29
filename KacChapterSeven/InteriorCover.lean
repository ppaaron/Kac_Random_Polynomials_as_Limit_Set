import KacChapterSeven.BoundaryAnnuli

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem interior_cover {m b : Path} {L ρ : ℝ} {M : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hM : 0 < M)
    (hr : 0 < ρ) (hρ : ρ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Icc (0:ℝ) 1 ⊆
      (gapZone L n ∪ ordinaryZone m L M n) ∪ endRegions n ∪
        ⋃ p ∈ boundaryAnnuli L ρ n, annulusZone p := by
  classical
  filter_upwards [eventually_ge_atTop 3, trim_growth.eventually
    (eventually_ge_atTop (10+Real.log L+4.1*(M:ℝ))),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 16),
    (Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop).eventually
      (eventually_ge_atTop 3)] with n hn hh ht hl x hx
  by_cases he : x ∈ endRegions n
  · exact Or.inl (Or.inr he)
  obtain ⟨_,_,t,ht',rfl⟩ := middle_bounds hx ht he
  rcases time_cover hp hL hM hh ht'.1 ht'.2 with hv|hv
  · exact Or.inl (Or.inl hv)
  obtain ⟨p,hp',hj,hm⟩ := middle_annulus hr hρ ht hl hx he
  obtain ⟨u,hu,a,ha,ha'⟩ := hv
  have htu : t = u := by
    rw [logPoint,logPoint,Real.exp_eq_exp,neg_inj,Real.exp_eq_exp,neg_inj] at hu
    exact hu.symm
  subst u
  have hh' := (mem_annulusFamily hr hn (false,p)).mpr hp'
  refine Or.inr (mem_iUnion₂.mpr ⟨p,Finset.mem_biUnion.mpr
    ⟨a,ha,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hh').1).2,
      hp',?_⟩⟩,hm⟩)
  exact (abs_sub_le _ t _).trans (by linarith only [hj,ha'])

theorem side_interior_upper {m b : Path} {L ρ : ℝ} {M : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hM : 0 < M)
    (hr : 0 < ρ) (hρ : ρ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Path) (σ : ℝ),
      x ∉ sliceExcess (boundaryAnnuli L ρ n) n σ ρ →
      sideRoots x n σ (Icc 0 1) ≤ sideRoots x n σ (gapZone L n) +
        sideRoots x n σ (ordinaryZone m L M n) + sideRoots x n σ (endRegions n) +
        ρ*Real.log n := by
  filter_upwards [interior_cover hp hL hM hr hρ] with n hn x σ hx
  let P := kacPolynomial (fun j => σ^j*x j) n
  have h := (realRootCount_mono P hn).trans ((realRootCount_union_le _ _ _).trans
    (Nat.add_le_add ((realRootCount_union_le _ _ _).trans (Nat.add_le_add_right
      (realRootCount_union_le _ _ _) _)) (realRootCount_union_finset_le_sum _ _ _)))
  have hv := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hv
  exact hv.trans (add_le_add_right (le_of_not_ge hx) _)

end KacChapterSeven
