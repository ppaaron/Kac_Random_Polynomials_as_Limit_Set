import KacLimitSet2611.GrowingBlockPrefixSums

/-! The error variance on an interval of whole blocks splits at a
deterministic cutoff in the block index. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem growingBlockCoordinate_le_self {d : ℕ → ℕ} (hd : ∀ i, 0<d i) (n : ℕ) :
    (growingBlockCoordinate hd n).1 ≤ n := by
  have h := growingBlockIndex_mem (growingBlockCoordinate hd n)
  rw [growingBlockCoordinate_spec] at h
  exact (le_growingBlockStart hd _).trans h.1

theorem sum_growingBlockLength_le_interval {d : ℕ → ℕ} (hd : ∀ i,0<d i)
    (hm : Monotone d) {a b N : ℕ} (hab : a≤b) (hbN : b≤N) :
    ∑ i∈Ico (growingBlockCoordinate hd a).1 (growingBlockCoordinate hd b).1,(d i:ℝ) ≤
      (b-a:ℕ)+(d N:ℝ) := by
  let k := (growingBlockCoordinate hd a).1
  let l := (growingBlockCoordinate hd b).1
  have ham := growingBlockIndex_mem (growingBlockCoordinate hd a)
  have hbm := growingBlockIndex_mem (growingBlockCoordinate hd b)
  rw [growingBlockCoordinate_spec,growingBlockStart_succ] at ham
  rw [growingBlockCoordinate_spec] at hbm
  have hdN : d k≤d N := hm ((growingBlockCoordinate_le_self hd a).trans (hab.trans hbN))
  have h₁ : a≤growingBlockStart d k+d N := ham.2.le.trans (Nat.add_le_add_left hdN _)
  have h₂ : growingBlockStart d l ≤ b := hbm.1
  have h : growingBlockStart d l+a≤b+growingBlockStart d k+d N := by omega
  change ∑ i∈Ico k l,(d i:ℝ) ≤ _
  rw [sum_Ico_growingBlockLength (growingBlockCoordinate_monotone hd hab),Nat.cast_sub hab]
  have hh : (growingBlockStart d l:ℝ)+a≤(b:ℝ)+growingBlockStart d k+d N := by exact_mod_cast h
  linarith only [hh]

theorem sum_rpow_growingBlockLength_le
    {d : ℕ → ℕ} (hd : ∀ i,0<d i) (hm : Monotone d) {r : ℝ} (hr : r≤1)
    {a b N : ℕ} (hab : a≤b) (hbN : b≤N) (u : ℕ) :
    let k := (growingBlockCoordinate hd a).1
    let l := (growingBlockCoordinate hd b).1
    ∑ i∈Ico k l,(d i:ℝ)^r ≤
      (if k<u then (growingBlockStart d u:ℝ) else 0) +
        ((b-a:ℕ)+(d N:ℝ))*(d u:ℝ)^(r-1) := by
  dsimp only
  let k := (growingBlockCoordinate hd a).1
  let l := (growingBlockCoordinate hd b).1
  let S := Ico k l
  let H := S.filter (· < u)
  let L := S.filter (fun i => ¬i < u)
  have hdp (i : ℕ) : 0 < (d i:ℝ) := Nat.cast_pos.mpr (hd i)
  have h₁ (i : ℕ) : 1≤(d i:ℝ) := Nat.one_le_cast.mpr (hd i)
  have hEarly : (∑ i∈H,(d i:ℝ)^r) ≤ if k<u then (growingBlockStart d u:ℝ) else 0 := by
    by_cases hk : k<u
    · rw [if_pos hk]
      calc
        _ ≤ ∑ i∈H,(d i:ℝ) := Finset.sum_le_sum (fun i _ => by
          simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (h₁ i) hr))
        _ ≤ ∑ i∈range u,(d i:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
          · exact fun i _ _ => Nat.cast_nonneg _
        _ = _ := by simp only [growingBlockStart,Nat.cast_sum]
    · rw [if_neg hk]
      have he : H=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi =>
        hk ((Finset.mem_Ico.mp (mem_filter.mp hi).1).1.trans_lt (mem_filter.mp hi).2))
      rw [he,Finset.sum_empty]
  have hLate : ∑ i∈L,(d i:ℝ)^r ≤ ((b-a:ℕ)+(d N:ℝ))*(d u:ℝ)^(r-1) := by
    have hP : 0 ≤ (d u:ℝ)^(r-1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      _ ≤ ∑ i∈L,(d i:ℝ)*(d u:ℝ)^(r-1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hui : u ≤ i := le_of_not_gt (mem_filter.mp hi).2
        have hp := Real.rpow_le_rpow_of_nonpos (hdp u)
          (Nat.cast_le.mpr (hm hui)) (sub_nonpos.mpr hr)
        calc
          _ = (d i:ℝ)*(d i:ℝ)^(r-1) := by
            calc
              _ = (d i:ℝ)^(1+(r-1)) := congrArg (fun p : ℝ => (d i:ℝ)^p) (by ring)
              _ = _ := by rw [Real.rpow_add (hdp i),Real.rpow_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = (∑ i∈L,(d i:ℝ))*(d u:ℝ)^(r-1) := by rw [Finset.sum_mul]
      _ ≤ (∑ i∈S,(d i:ℝ))*(d u:ℝ)^(r-1) := mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_growingBlockLength_le_interval hd hm hab hbN) hP
  change ∑ i∈S,(d i:ℝ)^r ≤ (if k<u then (_:ℝ) else 0)+_
  have hsum : (∑ i∈H,(d i:ℝ)^r)+(∑ i∈L,(d i:ℝ)^r) = ∑ i∈S,(d i:ℝ)^r :=
    Finset.sum_filter_add_sum_filter_not S (· < u) _
  rw [←hsum]
  exact add_le_add hEarly hLate

end KacLimitSet2611

