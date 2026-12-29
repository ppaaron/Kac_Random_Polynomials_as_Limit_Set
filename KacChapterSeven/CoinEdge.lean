import KacChapterSeven.ProductLower

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def restorations := clocks.prod coins
instance restorations_prob : IsProbabilityMeasure restorations := by
  unfold restorations
  infer_instance

def winnerGivesSign (N : ℕ) (p z σ : ℝ) (E : Set Path) (f : Path × Path → ℝ) :=
  ∀ x ∉ E, (∀ i, 0 < x i) → ∀ u : Path, (∀ i, |u i| = 1) →
    ∀ j ∈ Finset.range N, x ∈ raceWin (Finset.range N) (geoRate p) j →
      raceTime (geoRate p) j x ≤ z →
      runnerMass 3999 (Finset.range N) (geoRate p) j x < 1-signReserve →
      0 < f (x,u) * (σ^j * u j)

theorem conditional_flip {N M : ℕ} (hMN : M ≤ N) {p z z' σ : ℝ} (hp : p < 1)
    (hσ : |σ| = 1) {f g : Path × Path → ℝ} {E : Set Path}
    (hf : winnerGivesSign N p z σ E f)
    (hg : winnerGivesSign N (p/gridStretch) z' σ E g)
    {x : Path} (hx : ∀ i, 0 < x i) (he : x ∉ E)
    (hs : x ∈ winnerChange N M p)
    (h₁ : strongWinner (Finset.range N) (geoRate p) z x)
    (h₂ : strongWinner (Finset.range N) (geoRate (p/gridStretch)) z' x) :
    1/2 ≤ coins.real {u | f (x,u) * g (x,u) < 0} := by
  obtain ⟨i,hi,hw,ht,hu⟩ := h₁
  obtain ⟨j,hj,hw',ht',hu'⟩ := h₂
  obtain ⟨k,hk,hk₁,hk₂⟩ := mem_iUnion₂.mp hs
  have hki : k=i := by
    by_contra hne
    exact Set.disjoint_left.mp (win_disjoint _ (geo_pos hp)
      (Finset.range_mono hMN hk) hi hne) hk₁ hw
  have hij : i ≠ j := by
    intro heq
    rw [hki,heq] at hk₂
    exact hk₂ hw'
  have hσ' : σ ≠ 0 := abs_pos.mp (by rw [hσ]; norm_num)
  rw [←opposite_coins hij (pow_ne_zero i hσ') (pow_ne_zero j hσ')]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [all_coin_abs] with u huabs hsign
  have hv := mul_pos (hf x he hx u huabs _ hi hw ht hu) (hg x he hx u huabs _ hj hw' ht' hu')
  rw [mul_mul_mul_comm] at hv
  exact neg_of_mul_pos_left hv (le_of_lt hsign)

end KacChapterSeven
