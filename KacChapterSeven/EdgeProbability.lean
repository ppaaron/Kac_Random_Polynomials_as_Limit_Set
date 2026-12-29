import KacChapterSeven.CoinEdge

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem flip_probability {p z z' σ : ℝ} (hp : 0 < p) (hp' : p ≤ 0.0001)
    (hσ : |σ| = 1) {N M : ℕ} (hMN : M+M ≤ N) (hm : 10^11 ≤ (M:ℝ)*p)
    {f g : Path × Path → ℝ} (hf : Measurable f) (hg : Measurable g)
    {E : Set Path} (he : MeasurableSet E) (hE : clocks.real E ≤ 0.00000001)
    (hz : 0 ≤ z) (hz' : 0 ≤ z')
    (ht : Real.exp (-(rateSum p N*z)) ≤ 0.00000001)
    (ht' : Real.exp (-(rateSum (p/gridStretch) N*z')) ≤ 0.00000001)
    (ha : winnerGivesSign N p z σ E f)
    (hb : winnerGivesSign N (p/gridStretch) z' σ E g) :
    0.00049965 ≤ restorations.real {y | f y*g y < 0} := by
  let q := p/gridStretch
  let s := Finset.range N
  let F (u b : ℝ) := {x | ¬strongWinner s (geoRate u) b x}
  have hF (u b : ℝ) : MeasurableSet (F u b) := (strongWinner_meas _ _ _).compl
  let A := winnerChange N M p \ (E ∪ F p z ∪ F q z')
  have hA : MeasurableSet A := (winnerChange_meas _ _ _).diff
    ((he.union (hF _ _)).union (hF _ _))
  have hn : 0 < M := by
    by_contra! h
    rw [show M=0 by omega,Nat.cast_zero,zero_mul] at hm
    norm_num at hm
  have hs : s.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hp₁ : p < 1 := by linarith
  have hq : q < 1 := (div_lt_one (zero_lt_one.trans stretch_gt)).mpr (hp₁.trans stretch_gt)
  have h₁ : clocks.real (F p z) ≤ 0.000000126+0.00000001 :=
    (strong_winner_bound hs (geo_pos hp₁) hz).trans (add_le_add le_rfl ht)
  have h₂ : clocks.real (F q z') ≤ 0.000000126+0.00000001 :=
    (strong_winner_bound hs (geo_pos hq) hz').trans (add_le_add le_rfl ht')
  have hu := (measureReal_union_le (E ∪ F p z) (F q z')).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hE h₁)) h₂)
  have hmass : 0.00049965 ≤ clocks.real A*(1/2) := by
    unfold A
    linarith only [difference_lower (μ:=clocks) (winnerChange N M p) (E ∪ F p z ∪ F q z'),
      hu,switch_estimate hp hp' hMN hm]
  apply hmass.trans
  apply sections_lower hA (measurableSet_lt (hf.mul hg) measurable_const) (by norm_num)
  filter_upwards [clocks_positive] with x hx h
  exact conditional_flip (by omega : M ≤ N) hp₁ hσ ha hb hx
    (fun hh => h.2 (Or.inl (Or.inl hh))) h.1
    (not_not.mp fun hh => h.2 (Or.inl (Or.inr hh)))
    (not_not.mp fun hh => h.2 (Or.inr hh))

end KacChapterSeven
