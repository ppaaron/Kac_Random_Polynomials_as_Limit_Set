import KacLimitSet2611.BlockEventSecondMoment

/-! A symmetric joint probability bound indexed by the lag gives a bound
on the second moment of the number of successful indices. -/

open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem sum_lag_le {K : ℕ} (i : Fin K) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) :
    (∑ j ∈ Finset.Ioi i, h (j.val-i.val)) ≤ ∑ n ∈ Finset.Icc 1 K,h n := by
  let f (j : Fin K) := j.val-i.val
  have hf : Set.InjOn f (Finset.Ioi i : Set (Fin K)) := by
    intro j hj l hl eq
    have hji := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    have hli := Fin.lt_def.mp (Finset.mem_Ioi.mp hl)
    apply Fin.eq_of_val_eq
    dsimp only [f] at eq
    omega
  change (∑ j ∈ Finset.Ioi i,h (f j)) ≤ _
  rw [← Finset.sum_image hf]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hh n)
  intro n hn
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
  have hj' := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
  have hK := j.isLt
  simp only [Finset.mem_Icc, f]
  omega

private theorem sum_rev_lag_le {K : ℕ} (i : Fin K) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) :
    (∑ j ∈ Finset.Iio i, h (i.val-j.val)) ≤ ∑ n ∈ Finset.Icc 1 K,h n := by
  let f (j : Fin K) := i.val-j.val
  have hf : Set.InjOn f (Finset.Iio i : Set (Fin K)) := by
    intro j hj l hl eq
    have hji := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
    have hli := Fin.lt_def.mp (Finset.mem_Iio.mp hl)
    apply Fin.eq_of_val_eq
    dsimp only [f] at eq
    omega
  change (∑ j ∈ Finset.Iio i,h (f j)) ≤ _
  rw [← Finset.sum_image hf]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hh n)
  intro n hn
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
  have hj' := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
  have hK := i.isLt
  simp only [Finset.mem_Icc, f]
  omega

theorem sum_pair_lag_bound {K : ℕ} (r : Fin K → Fin K → ℝ)
    (hSymm : ∀ i j, r i j = r j i) (D U : ℝ) (hD : 0 ≤ D)
    (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n)
    (hdiag : ∀ i, r i i ≤ U) (hoff : ∀ i j, i < j → r i j ≤ D*h (j.val-i.val)) :
    (∑ i : Fin K, ∑ j : Fin K, r i j) ≤ (K:ℝ)*(U+2*D*∑ n ∈ Finset.Icc 1 K,h n) := by
  have hb (i : Fin K) : (∑ j : Fin K, r i j) ≤ U+2*D*∑ n ∈ Finset.Icc 1 K,h n := by
    have hsplit : (Finset.univ : Finset (Fin K)) = insert i (Finset.Iio i ∪ Finset.Ioi i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi,
        true_iff]
      rcases lt_trichotomy j i with hlt | he | hlt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl he
      · exact Or.inr (Or.inr hlt)
    have hmem : i ∉ Finset.Iio i ∪ Finset.Ioi i := by simp
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr (fun _ hl hr => (Finset.mem_Iio.mp hl).asymm (Finset.mem_Ioi.mp hr))
    have hu : (∑ j ∈ Finset.Ioi i, r i j) ≤ D*∑ n ∈ Finset.Icc 1 K,h n := by
      calc
        _ ≤ ∑ j ∈ Finset.Ioi i, D*h (j.val-i.val) :=
          Finset.sum_le_sum (fun j hj => hoff _ _ (Finset.mem_Ioi.mp hj))
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_lag_le i h hh) hD
    have hl : (∑ j ∈ Finset.Iio i, r i j) ≤ D*∑ n ∈ Finset.Icc 1 K,h n := by
      calc
        _ ≤ ∑ j ∈ Finset.Iio i, D*h (i.val-j.val) :=
          Finset.sum_le_sum (fun j hj => (hSymm i j).trans_le (hoff _ _ (Finset.mem_Iio.mp hj)))
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_rev_lag_le i h hh) hD
    rw [hsplit,Finset.sum_insert hmem,Finset.sum_union hdisj]
    linarith [hdiag i]
  calc
    _ ≤ ∑ _ : Fin K, (U+2*D*∑ n ∈ Finset.Icc 1 K,h n) := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp [mul_add]

theorem finite_block_lag_union_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : ℕ} (E : Fin K → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) (D U P : ℝ) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n)
    (hlo : ∀ i, P ≤ μ.real (E i)) (hhi : ∀ i, μ.real (E i) ≤ U)
    (hoff : ∀ i j, i < j → μ.real (E i∩E j) ≤ D*h (j.val-i.val)) :
    ((K:ℝ)*P)^2 ≤ μ.real (⋃ i, E i) * ((K:ℝ)*(U+2*D*∑ n ∈ Finset.Icc 1 K,h n)) := by
  have hs : ((K:ℝ)*P) ≤ ∑ i : Fin K, μ.real (E i) := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) (fun i _ => hlo i))
  have hk := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hP) hs 2
  have hsecond := finite_event_union_second_moment (μ := μ) Finset.univ E hm
  simp only [Finset.mem_univ, iUnion_true] at hsecond
  have hLag := sum_pair_lag_bound (fun i j => μ.real (E i∩E j))
    (fun i j => congrArg μ.real (inter_comm (E i) (E j))) D U hD h hh
    (fun i => by simpa using hhi i) hoff
  exact hk.trans (hsecond.trans (mul_le_mul_of_nonneg_left hLag measureReal_nonneg))

end KacLimitSet2611
