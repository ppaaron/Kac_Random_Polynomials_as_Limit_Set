import KacChapterSeven.RunnerError

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem error_volume_bound {D : ℕ} (hD : 0 < D) {w : Path} (hw : ∀ i, 0 < w i)
    {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) {L : ℝ} (hL : 0 ≤ L) :
    (1-L)*clocks.real (raceError D s w L j) ≤
      (w j / ∑ i ∈ s, w i) * (L/D+2/(D:ℝ)^2) := by
  have h := error_volume hD hw s j hL
  have h₁ := race_moment hw hj 1
  have h₂ := race_moment hw hj 2
  simp only [pow_one] at h₁
  unfold raceTime at h
  rw [h₁,h₂] at h
  apply h.trans_eq
  have hp := race_sum_pos hw hj
  norm_num [Nat.factorial]
  field_simp

def signReserve : ℝ := 1/1000000

def dominanceLoss (s : Finset ℕ) (w : Path) :=
  ⋃ j ∈ s, raceError 3999 s w signReserve j

theorem dominance_loss {s : Finset ℕ} (hs : s.Nonempty) {w : Path} (hw : ∀ i, 0 < w i) :
    clocks.real (dominanceLoss s w) ≤ 0.000000126 := by
  have h := Finset.sum_le_sum (s := s) (fun j hj =>
    error_volume_bound (by decide : 0 < 3999) hw hj
      (show 0 ≤ signReserve by norm_num [signReserve]))
  obtain ⟨j,hj⟩ := hs
  rw [←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_div,div_self (race_sum_pos hw hj).ne',
    one_mul] at h
  apply (measureReal_biUnion_finset_le _ _).trans
  norm_num [signReserve] at h ⊢
  linarith only [h]

def strongWinner (s : Finset ℕ) (w : Path) (z : ℝ) (x : Path) :=
  ∃ j ∈ s, x ∈ raceWin s w j ∧ raceTime w j x ≤ z ∧
    runnerMass 3999 s w j x < 1-signReserve

theorem strong_winner_bound {s : Finset ℕ} (hs : s.Nonempty) {w : Path} (hw : ∀ i, 0 < w i)
    {z : ℝ} (hz : 0 ≤ z) :
    clocks.real {x | ¬ strongWinner s w z x} ≤
      0.000000126 + Real.exp (-((∑ i ∈ s, w i)*z)) := by
  have hu : {x | ¬ strongWinner s w z x} ≤ᵐ[clocks] (dominanceLoss s w ∪ raceTest s w z : Set Path) := by
    filter_upwards [winner_ae hs hw] with x hx he
    obtain ⟨j,hj,hh⟩ := hx
    by_cases hl : 1-signReserve ≤ runnerMass 3999 s w j x
    · exact Or.inl (mem_iUnion₂.mpr ⟨j,hj,hh,hl⟩)
    have ht : z < raceTime w j x :=
      lt_of_not_ge (fun h => he ⟨j,hj,hh,h,lt_of_not_ge hl⟩)
    right
    apply mem_iInter₂.mpr
    intro i hi
    have hv : z < x i/w i := by
      by_cases h : i=j
      · subst i; exact ht
      · exact ht.trans (win_strict hw hi h hh)
    exact (mul_comm (w i) z).trans_lt ((lt_div_iff₀ (hw i)).mp hv)
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu)
  apply h.trans
  exact (measureReal_union_le _ _).trans
    (add_le_add (dominance_loss hs hw) (raceTest_law s hw hz).le)

end KacChapterSeven
