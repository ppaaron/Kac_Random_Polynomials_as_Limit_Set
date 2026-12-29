import KacChapterSeven.ClippedPartition

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem clipped_perturbation {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x : ℕ → ℝ} (hx : Monotone x) (m q : ℕ) (bad : Finset ℕ)
    {b δ : ℝ} (hb : b ∈ Icc (x 0) (x m)) (hδ : 0 < δ)
    (hF : {t | t∈Icc (x 0) b ∧ f t=0}.Finite)
    (hG : {t | t∈Icc (x 0) b ∧ g t=0}.Finite)
    (hclose : ∀ t∈Icc (x 0) b, |f t-g t| < δ ∧ |deriv f t-deriv g t| < δ)
    (hgood : ∀ j < m, j∉bad → δ < |f (x j)| ∧ δ < |f (x (j+1))| ∧
      ∀ t∈Icc (x j) (x (j+1)), |f t| ≤ δ → δ ≤ |deriv f t|)
    (hcap : ∀ j < m, {t | t∈Icc (x j) (x (j+1)) ∧ f t=0}.ncard ≤ q)
    (hfin : ∀ j < m, {t | t∈Icc (x j) (x (j+1)) ∧ f t=0}.Finite) :
    {t | t∈Icc (x 0) b ∧ f t=0}.ncard ≤
      {t | t∈Icc (x 0) b ∧ g t=0}.ncard + 1 + q*(bad.card+1) := by
  let F := {t | t∈Icc (x 0) b ∧ f t=0}
  let G := {t | t∈Icc (x 0) b ∧ g t=0}
  have hs (j : ℕ) (hj : x (j+1) ≤ b) : Icc (x j) (x (j+1)) ⊆ Icc (x 0) b :=
    Icc_subset_Icc (hx (Nat.zero_le j)) hj
  have ho (u : ℝ → ℝ) (j : ℕ) (hj : x (j+1) ≤ b) :
      Ioc (x j) (x (j+1)) ∩ {t | t∈Icc (x 0) b ∧ u t=0} =
        {t | t∈Ioc (x j) (x (j+1)) ∧ u t=0} := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs j hj (Ioc_subset_Icc_self h.1),h.2⟩⟩
  have hc (u : ℝ → ℝ) (j : ℕ) (h : u (x j)≠0) :
      {t | t∈Ioc (x j) (x (j+1)) ∧ u t=0} =
        {t | t∈Icc (x j) (x (j+1)) ∧ u t=0} := by
    ext t
    refine ⟨fun ht => ⟨Ioc_subset_Icc_self ht.1,ht.2⟩,fun ht => ⟨⟨?_,ht.1.2⟩,ht.2⟩⟩
    exact lt_of_le_of_ne ht.1.1 (fun he => h (he ▸ ht.2))
  have heq (j : ℕ) (hj : j < m) (hne : j∉bad) (hu : x (j+1) ≤ b) :
      (Ioc (x j) (x (j+1)) ∩ F).ncard ≤ (Ioc (x j) (x (j+1)) ∩ G).ncard := by
    obtain ⟨ha,hb',htrans⟩ := hgood j hj hne
    have hf₀ : f (x j)≠0 := abs_pos.mp (hδ.trans ha)
    have hg₀ : g (x j)≠0 := by
      intro h
      have hh := (hclose (x j) (hs j hu ⟨le_rfl,hx (Nat.le_succ j)⟩)).1
      rw [h,sub_zero] at hh
      exact (not_lt_of_gt ha) hh
    dsimp only [F,G]
    rw [ho f j hu,ho g j hu,hc f j hf₀,hc g j hg₀]
    exact (interval_ncard_eq_of_small_value_derivative_perturbation hδ hf hg ha hb'
      (fun t ht => (hclose t (hs j hu ht)).1)
      (fun t ht => (hclose t (hs j hu ht)).2) htrans).le
  have hq (j : ℕ) (hj : j < m) : (Ioc (x j) (x (j+1)) ∩ F).ncard ≤ q :=
    (ncard_le_ncard (s := Ioc (x j) (x (j+1)) ∩ F)
      (t := {t | t∈Icc (x j) (x (j+1)) ∧ f t=0}) (fun _ ht => ⟨Ioc_subset_Icc_self ht.1,ht.2.2⟩) (hfin _ hj)).trans (hcap j hj)
  have h := clipped_partition hF hG x hx m q bad hb heq hq
  rw [inter_eq_self_of_subset_right (show F ⊆ Icc (x 0) b from fun _ ht => ht.1),
    inter_eq_self_of_subset_right (show G ⊆ Icc (x 0) b from fun _ ht => ht.1)] at h
  exact h

end KacChapterSeven
