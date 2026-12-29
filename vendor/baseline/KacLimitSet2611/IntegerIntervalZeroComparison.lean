import KacLimitSet2611.PartitionPerturbationCount

/-! Consecutive integer cells may have separate tolerances. If every cell
is good, the only discrepancy allowed by the partition bound is the left endpoint. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

theorem abs_ncard_zeroSet_integer_interval_le_one
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {J K : ℕ} (hJK : J ≤ K) (δ : ℕ → ℝ)
    (hδ : ∀ j, 0 < δ j)
    (hF : {t | t∈Icc (J:ℝ) K ∧ f t=0}.Finite)
    (hG : {t | t∈Icc (J:ℝ) K ∧ g t=0}.Finite)
    (hgood : ∀ j, J ≤ j → j < K →
      δ j < |f (j:ℝ)| ∧ δ j < |f ((j:ℝ)+1)| ∧
        ∀ t∈Icc (j:ℝ) ((j:ℝ)+1), |f t| ≤ δ j → δ j ≤ |deriv f t|)
    (hclose : ∀ j, J ≤ j → j < K → ∀ t∈Icc (j:ℝ) ((j:ℝ)+1),
      |f t-g t| < δ j ∧ |deriv f t-deriv g t| < δ j) :
    |({t | t∈Icc (J:ℝ) K ∧ f t=0}.ncard:ℝ)-
      ({t | t∈Icc (J:ℝ) K ∧ g t=0}.ncard:ℝ)| ≤ 1 := by
  let x (j : ℕ) : ℝ := ((J+j:ℕ):ℝ)
  let m := K-J
  let F := {t | t∈Icc (J:ℝ) K ∧ f t=0}
  let G := {t | t∈Icc (J:ℝ) K ∧ g t=0}
  have hmon : Monotone x := fun i j h => Nat.cast_le.mpr (Nat.add_le_add_left h J)
  have h0 : x 0=J := by simp [x]
  have hm : x m=K := by
    dsimp only [x,m]
    rw [Nat.add_comm,Nat.sub_add_cancel hJK]
  have hends (j : ℕ) : x (j+1)=x j+1 := by unfold x; push_cast; ring
  have hEq (j : ℕ) (hj : j < m) (_ : j∉(∅ : Finset ℕ)) :
      (Ioc (x j) (x (j+1)) ∩ F).ncard=(Ioc (x j) (x (j+1)) ∩ G).ncard := by
    have hJ : J ≤ J+j := Nat.le_add_right _ _
    have hK : J+j < K := by omega
    have hs : Icc (x j) (x (j+1)) ⊆ Icc (J:ℝ) K := by
      rw [←h0,←hm]
      exact Icc_subset_Icc (hmon (Nat.zero_le j)) (hmon (Nat.succ_le_of_lt hj))
    obtain ⟨ha,hb,htrans⟩ := hgood (J+j) hJ hK
    have hgclose (t : ℝ) (ht : t∈Icc (x j) (x (j+1))) :
        |f t-g t| < δ (J+j) ∧ |deriv f t-deriv g t| < δ (J+j) := by
      rw [hends] at ht
      exact hclose (J+j) hJ hK t ht
    have hf₀ : f (x j)≠0 := abs_pos.mp ((hδ _).trans ha)
    have hg₀ : g (x j)≠0 := by
      intro hz
      have hh := (hgclose (x j) ⟨le_rfl,hmon (Nat.le_succ j)⟩).1
      rw [hz,sub_zero] at hh
      exact (not_lt_of_gt ha) hh
    have he (u : ℝ → ℝ) (hu : u (x j)≠0) :
        Ioc (x j) (x (j+1)) ∩ {t | t∈Icc (J:ℝ) K ∧ u t=0} =
          {t | t∈Icc (x j) (x (j+1)) ∧ u t=0} := by
      ext t
      refine ⟨fun h => ⟨Ioc_subset_Icc_self h.1,h.2.2⟩,
        fun h => ⟨⟨?_,h.1.2⟩,hs h.1,h.2⟩⟩
      exact lt_of_le_of_ne h.1.1 (fun he => hu (he ▸ h.2))
    dsimp only [F,G]
    rw [he f hf₀,he g hg₀,hends]
    exact interval_ncard_eq_of_small_value_derivative_perturbation (hδ (J+j)) hf hg ha hb
      (fun t ht => (hclose _ hJ hK t ht).1) (fun t ht => (hclose _ hJ hK t ht).2) htrans
  have h := abs_card_partition_difference_le_bad hF hG x hmon m ∅ hEq
  rw [h0,hm] at h
  have he (u : ℝ → ℝ) : Icc (J:ℝ) K ∩ {t | t∈Icc (J:ℝ) K ∧ u t=0} =
      {t | t∈Icc (J:ℝ) K ∧ u t=0} := inter_eq_right.mpr (fun _ h => h.1)
  simpa only [he,Finset.notMem_empty,Finset.filter_false,Finset.sum_empty,add_zero] using h

end KacLimitSet2611
