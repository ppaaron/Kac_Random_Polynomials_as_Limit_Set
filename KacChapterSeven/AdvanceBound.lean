import KacChapterSeven.EarlyMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def advanceBound (A : ℝ) := 2*(A+18)

def advanceFailure (m : Path) (n : ℕ) (A : ℝ) :=
  {w | ∃ N : ℕ, advanceBound A*Real.log n ≤ leadSum m 0 N n w}

theorem advance_meas (m : Path) (n : ℕ) (A : ℝ) : MeasurableSet (advanceFailure m n A) := by
  unfold advanceFailure
  simp only [setOf_exists]
  exact MeasurableSet.iUnion fun N => measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (tableEntry_meas i).fst))

theorem advance_bound {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (A : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    (tableLaw m).real (advanceFailure m n A) ≤ (n:ℝ)^(-A) := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hl : Real.log ((n:ℝ)+1) ≤ 2*Real.log n := by
    have hs : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith
    have hv := Real.log_le_log (by positivity) hs
    rwa [Real.log_pow,Nat.cast_ofNat] at hv
  apply (leadSum_bound hp hL le_rfl n _).trans
  rw [Real.rpow_def_of_pos (by positivity),Real.exp_le_exp,neg_zero,zero_div,Real.exp_zero,
    advanceBound]
  linarith only [ht,hl]

theorem advance_subset {m : Path} {w : MarkTable} (hv : validMarks (byLayer w))
    {n : ℕ} {A : ℝ} (ha : w ∉ advanceFailure m n A)
    (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, p.2 ≤ n ∧ flagAt p w = 1 ∧ 0 ≤ leadDistance m p.1 p.2) :
    (∑ p ∈ s, (1+leadDistance m p.1 p.2)) < advanceBound A*Real.log n := by
  let N := s.sup Prod.fst+1
  have hsub : s ⊆ markRectangle N n := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f:=Prod.fst) hp)),Finset.mem_range.mpr (Nat.lt_succ_of_le (hs p hp).1)⟩
  have he : (∑ p ∈ s, (1+leadDistance m p.1 p.2)) = ∑ p ∈ s, leadWeight m 0 p * flagAt p w :=
    Finset.sum_congr rfl (fun p hp => by rw [leadWeight,if_pos (hs p hp).2.2,(hs p hp).2.1,mul_one])
  rw [he]
  apply lt_of_le_of_lt _ (not_le.mp (show ¬advanceBound A*Real.log n ≤ leadSum m 0 N n w from
    fun h => ha ⟨N,h⟩))
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro p _ _
  have h : flagAt p w = 0 ∨ flagAt p w = 1 := (hv p.1 p.2).1
  apply mul_nonneg _ (h.elim (fun h => h.ge) (fun h => zero_le_one.trans h.ge))
  unfold leadWeight
  split_ifs with h
  · exact add_nonneg zero_le_one h
  · exact le_rfl

theorem advance_max {m : Path} {w : MarkTable} (hv : validMarks (byLayer w))
    {n : ℕ} {A : ℝ} (ha : w ∉ advanceFailure m n A) {i j : ℕ} (hj : j ≤ n)
    (hf : flagAt (i,j) w = 1) : leadDistance m i j < advanceBound A*Real.log n := by
  by_cases h : 0 ≤ leadDistance m i j
  · have hu := advance_subset hv ha {(i,j)} (by
      intro p hp
      obtain rfl := Finset.mem_singleton.mp hp
      exact ⟨hj,hf,h⟩)
    rw [Finset.sum_singleton] at hu
    exact (le_add_of_nonneg_left zero_le_one).trans_lt hu
  · have hu := advance_subset hv ha ∅ (by simp)
    rw [Finset.sum_empty] at hu
    exact (not_le.mp h).trans hu

end KacChapterSeven
