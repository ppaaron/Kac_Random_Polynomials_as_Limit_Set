import KacLimitSet2611.PartitionRootComparison
import KacFiniteMomentLimitSet.LocalIntervalZeroStability

/-! Local zero stability on the good cells yields an additive bound
in terms of the number of bad cells and the maximum local count. -/
set_option autoImplicit false

open Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem local_abs_ncard_partition_le_of_cellwise_perturbation
    {f g : ℝ → ℝ} {x : ℕ → ℝ} (hx : Monotone x) (m q : ℕ) (bad : Finset ℕ)
    (hf : ContinuousOn f (Icc (x 0) (x m))) (hg : ContinuousOn g (Icc (x 0) (x m)))
    {δ : ℝ} (hδ : 0 < δ)
    (hF : {t | t∈Icc (x 0) (x m) ∧ f t=0}.Finite)
    (hG : {t | t∈Icc (x 0) (x m) ∧ g t=0}.Finite)
    (hclose : ∀ t∈Icc (x 0) (x m), |f t-g t| < δ ∧ |deriv f t-deriv g t| < δ)
    (hgood : ∀ j < m, j∉bad → δ < |f (x j)| ∧ δ < |f (x (j+1))| ∧
      ∀ t∈Icc (x j) (x (j+1)), |f t| ≤ δ → δ ≤ |deriv f t|)
    (hcap : ∀ j < m, {t | t∈Icc (x j) (x (j+1)) ∧ f t=0}.ncard ≤ q ∧
      {t | t∈Icc (x j) (x (j+1)) ∧ g t=0}.ncard ≤ q) :
    |({t | t∈Icc (x 0) (x m) ∧ f t=0}.ncard:ℝ)-
      ({t | t∈Icc (x 0) (x m) ∧ g t=0}.ncard:ℝ)| ≤ 1+2*(q:ℝ)*(bad.card:ℝ) := by
  let F := {t | t∈Icc (x 0) (x m) ∧ f t=0}
  let G := {t | t∈Icc (x 0) (x m) ∧ g t=0}
  have hs (j : ℕ) (hj : j < m) : Icc (x j) (x (j+1)) ⊆ Icc (x 0) (x m) :=
    Icc_subset_Icc (hx (Nat.zero_le j)) (hx (Nat.succ_le_of_lt hj))
  have ho (u : ℝ → ℝ) (j : ℕ) (hj : j < m) :
      Ioc (x j) (x (j+1)) ∩ {t | t∈Icc (x 0) (x m) ∧ u t=0} =
        {t | t∈Ioc (x j) (x (j+1)) ∧ u t=0} := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs j hj (Ioc_subset_Icc_self h.1),h.2⟩⟩
  have hc (u : ℝ → ℝ) (j : ℕ) (h : u (x j)≠0) :
      {t | t∈Ioc (x j) (x (j+1)) ∧ u t=0} =
        {t | t∈Icc (x j) (x (j+1)) ∧ u t=0} := by
    ext t
    refine ⟨fun ht => ⟨Ioc_subset_Icc_self ht.1,ht.2⟩,fun ht => ⟨⟨?_,ht.1.2⟩,ht.2⟩⟩
    exact lt_of_le_of_ne ht.1.1 (fun he => h (he ▸ ht.2))
  have heq (j : ℕ) (hj : j < m) (hb : j∉bad) :
      (Ioc (x j) (x (j+1)) ∩ F).ncard=(Ioc (x j) (x (j+1)) ∩ G).ncard := by
    obtain ⟨ha,hb',htrans⟩ := hgood j hj hb
    have hf₀ : f (x j)≠0 := abs_pos.mp (hδ.trans ha)
    have hg₀ : g (x j)≠0 := by
      intro h
      have hh := (hclose (x j) (hs j hj ⟨le_rfl,hx (Nat.le_succ j)⟩)).1
      rw [h,sub_zero] at hh
      exact (not_lt_of_gt ha) hh
    dsimp only [F,G]
    rw [ho f j hj,ho g j hj,hc f j hf₀,hc g j hg₀]
    exact local_interval_ncard_eq_of_small_value_derivative_perturbation hδ (hf.mono (hs j hj)) (hg.mono (hs j hj)) ha hb'
      (fun t ht => (hclose t (hs j hj ht)).1) (fun t ht => (hclose t (hs j hj ht)).2) htrans
  have hcap' (u : ℝ → ℝ) (j : ℕ) (hj : j < m)
      (hu : {t | t∈Icc (x 0) (x m) ∧ u t=0}.Finite) :
      (Ioc (x j) (x (j+1)) ∩ {t | t∈Icc (x 0) (x m) ∧ u t=0}).ncard ≤
        {t | t∈Icc (x j) (x (j+1)) ∧ u t=0}.ncard := by
    rw [ho u j hj]
    exact ncard_le_ncard (fun t ht => ⟨Ioc_subset_Icc_self ht.1,ht.2⟩)
      (hu.subset (fun t ht => ⟨hs j hj ht.1,ht.2⟩))
  have hpart := abs_card_partition_difference_le_bad hF hG x hx m bad heq
  have h₂ (u : ℝ → ℝ) : Icc (x 0) (x m) ∩ {t | t∈Icc (x 0) (x m) ∧ u t=0} =
      {t | t∈Icc (x 0) (x m) ∧ u t=0} := by
    exact inter_eq_right.mpr (fun _ ht => ht.1)
  rw [h₂ f,h₂ g] at hpart
  let U := (Finset.range m).filter (fun j => j∈bad)
  refine hpart.trans (add_le_add_right ?_ 1)
  calc
    _ ≤ ∑ _ ∈ U, (2*(q:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hf' := (hcap' f j hh hF).trans (hcap j hh).1
      have hg' := (hcap' g j hh hG).trans (hcap j hh).2
      simpa only [two_mul] using add_le_add (Nat.cast_le.mpr hf' : (_:ℝ) ≤ q)
        (Nat.cast_le.mpr hg' : (_:ℝ) ≤ q)
    _ = 2*(q:ℝ)*(U.card:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2))) (by positivity)

end KacFiniteMomentLimitSet
