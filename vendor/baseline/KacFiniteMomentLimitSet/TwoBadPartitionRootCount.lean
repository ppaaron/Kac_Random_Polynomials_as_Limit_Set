import KacFiniteMomentLimitSet.OneSidedPartitionRootCount

set_option autoImplicit false

open Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem zero_ncard_partition_le_two_bad_sets {f g : ℝ → ℝ} {x : ℕ → ℝ}
    (hx : Monotone x) (m q : ℕ) (transition gaussianBad : Finset ℕ)
    (hF : {t | t ∈ Icc (x 0) (x m) ∧ f t = 0}.Finite)
    (hG : {t | t ∈ Icc (x 0) (x m) ∧ g t = 0}.Finite)
    (hGood : ∀ j < m, j ∉ transition → j ∉ gaussianBad →
      {t | t ∈ Ioc (x j) (x (j+1)) ∧ g t = 0}.ncard ≤
        {t | t ∈ Ioc (x j) (x (j+1)) ∧ f t = 0}.ncard)
    (hCap : ∀ j < m, j ∉ transition → j ∈ gaussianBad →
      {t | t ∈ Icc (x j) (x (j+1)) ∧ g t = 0}.ncard ≤ q) :
    {t | t ∈ Icc (x 0) (x m) ∧ g t = 0}.ncard ≤
      {t | t ∈ Icc (x 0) (x m) ∧ f t = 0}.ncard + 1 +
        (∑ j ∈ (Finset.range m).filter (fun j => j ∈ transition),
          {t | t ∈ Icc (x j) (x (j+1)) ∧ g t = 0}.ncard) + q * gaussianBad.card := by
  classical
  have h := zero_ncard_partition_le_of_good_cells hx m (transition ∪ gaussianBad) hF hG
    (fun j hj hb => hGood j hj (fun ht => hb (mem_union.mpr (Or.inl ht)))
      (fun ht => hb (mem_union.mpr (Or.inr ht))))
  let r (j : ℕ) := {t | t ∈ Icc (x j) (x (j+1)) ∧ g t = 0}.ncard
  have hSums :
      (∑ j ∈ (Finset.range m).filter (fun j => j ∈ transition ∪ gaussianBad), r j) ≤
        (∑ j ∈ (Finset.range m).filter (fun j => j ∈ transition), r j) +
          q * gaussianBad.card := by
    have hPoint (j : ℕ) (hj : j ∈ Finset.range m) :
        (if j ∈ transition ∪ gaussianBad then r j else 0) ≤
          (if j ∈ transition then r j else 0) + (if j ∈ gaussianBad then q else 0) := by
      by_cases ht : j ∈ transition <;> by_cases hg : j ∈ gaussianBad
      · simp only [Finset.mem_union, ht, hg, true_or, ite_true]
        omega
      · simp only [Finset.mem_union, ht, hg, true_or, ite_true, ite_false, Nat.add_zero]
        exact le_rfl
      · simp only [Finset.mem_union, ht, hg, false_or, ite_true, ite_false, Nat.zero_add]
        exact hCap j (Finset.mem_range.mp hj) ht hg
      · simp only [Finset.mem_union, ht, hg, false_or, ite_false, Nat.zero_add]
        exact le_rfl
    calc
      _ = ∑ j ∈ Finset.range m, if j ∈ transition ∪ gaussianBad then r j else 0 := Finset.sum_filter ..
      _ ≤ ∑ j ∈ Finset.range m,
          ((if j ∈ transition then r j else 0) + (if j ∈ gaussianBad then q else 0)) := sum_le_sum hPoint
      _ = (∑ j ∈ (Finset.range m).filter (fun j => j ∈ transition), r j) +
          ((Finset.range m).filter (fun j => j ∈ gaussianBad)).card * q := by
        rw [sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := Nat.add_le_add_left (by
        have hc := Finset.card_le_card (show (Finset.range m).filter (fun j => j ∈ gaussianBad) ⊆ gaussianBad from
          fun j hj => (mem_filter.mp hj).2)
        nlinarith only [Nat.mul_le_mul_right q hc]) _
  exact h.trans (by dsimp only [r] at hSums; omega)

theorem zero_ncard_fin_partition_le_two_bad_sets {f g : ℝ → ℝ} {x : ℕ → ℝ}
    (hx : Monotone x) (m q : ℕ) (transition gaussianBad : Finset (Fin m))
    (hF : {t | t ∈ Icc (x 0) (x m) ∧ f t = 0}.Finite)
    (hG : {t | t ∈ Icc (x 0) (x m) ∧ g t = 0}.Finite)
    (hGood : ∀ j : Fin m, j ∉ transition → j ∉ gaussianBad →
      {t | t ∈ Ioc (x j.val) (x (j.val+1)) ∧ g t = 0}.ncard ≤
        {t | t ∈ Ioc (x j.val) (x (j.val+1)) ∧ f t = 0}.ncard)
    (hCap : ∀ j : Fin m, j ∉ transition → j ∈ gaussianBad →
      {t | t ∈ Icc (x j.val) (x (j.val+1)) ∧ g t = 0}.ncard ≤ q) :
    {t | t ∈ Icc (x 0) (x m) ∧ g t = 0}.ncard ≤
      {t | t ∈ Icc (x 0) (x m) ∧ f t = 0}.ncard + 1 +
        (∑ j ∈ transition, {t | t ∈ Icc (x j.val) (x (j.val+1)) ∧ g t = 0}.ncard) +
          q * gaussianBad.card := by
  classical
  let B := transition.map Fin.valEmbedding
  let G := gaussianBad.map Fin.valEmbedding
  have hMem (S : Finset (Fin m)) (i : Fin m) : i.val ∈ S.map Fin.valEmbedding ↔ i ∈ S := by
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hi
      have hji : j = i := Fin.ext he
      exact hji ▸ hj
    · intro hi
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  have h := zero_ncard_partition_le_two_bad_sets hx m q B G hF hG
    (fun j hj hb hg => hGood ⟨j, hj⟩ (fun ht => hb ((hMem transition ⟨j, hj⟩).mpr ht))
      (fun ht => hg ((hMem gaussianBad ⟨j, hj⟩).mpr ht)))
    (fun j hj hb hg => hCap ⟨j, hj⟩ (fun ht => hb ((hMem transition ⟨j, hj⟩).mpr ht))
      ((hMem gaussianBad ⟨j, hj⟩).mp hg))
  have hFilter : (Finset.range m).filter (fun j => j ∈ B) = B := by
    ext j
    constructor
    · exact fun hj => (Finset.mem_filter.mp hj).2
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  rw [hFilter] at h
  dsimp only [B, G] at h
  rw [Finset.sum_map, Finset.card_map] at h
  exact h

end KacFiniteMomentLimitSet
