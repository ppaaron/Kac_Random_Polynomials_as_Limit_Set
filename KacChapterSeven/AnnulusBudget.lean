import KacChapterSeven.TrimScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def badAnnuli (m b : Path) (L : ℝ) (n : ℕ) (z : GapWorld) :=
  (gapLabels L n).biUnion (fun i => (exceptionalWindows m b L (gapTrim n) n z i).biUnion
    fun j => windowAnnuli (cellStart L i.1 j))

theorem badAnnuli_card (m b : Path) (L : ℝ) (n : ℕ) (z : GapWorld) :
    ((badAnnuli m b L n z).card:ℝ) ≤ windowMass m b L (gapTrim n) n z * 32 := by
  unfold badAnnuli windowMass
  apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
  rw [Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
  rw [Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ (32:ℝ) ?_).trans_eq (nsmul_eq_mul _ _)
  intro j _
  exact_mod_cast window_annuli_count _

theorem badAnnuli_budget {L ρ δ : ℝ} (hL : 30 ≤ L) (hr : 0 < ρ) (m b : Path) :
    ∀ᶠ n : ℕ in atTop, ∀ z, GoodWindows m b L (δ/64) n z → ∀ σ : ℝ,
      sliceExcess (badAnnuli m b L n z) n σ ρ ⊆ shortAnnuli n (fun _ => σ) δ ρ := by
  classical
  filter_upwards [admissible_annuli hL hr,eventually_ge_atTop 3] with n ha hn z hz σ
  refine slice_short hr hn ?_ ?_ σ
  · intro p hp
    obtain ⟨i,_,hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp'
    exact (ha i.1 j (Finset.mem_filter.mp hj).2.1).2 p hpj
  have hh := Real.log_nonneg (row_depth hn).1
  exact (mul_le_mul_of_nonneg_right (badAnnuli_card m b L n z) hh).trans
    (by linarith only [hz.1])

end KacChapterSeven
