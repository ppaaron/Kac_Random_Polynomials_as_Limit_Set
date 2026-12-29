import KacFiniteMomentLimitSet.SparseBandCompact

set_option autoImplicit false

/-! A finite interval cover of the signed sparse transition region, with
constants uniform in coefficients and exponents. The polynomial dependence
on the number of terms is weaker than the sharper component count in B.16,
but suffices when that number is fixed in the Gaussian comparison. -/

open Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def sparseTransitionBand {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (r : ℝ) : Set ℝ :=
  closedRealBand (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r)

theorem sparse_transition_interval_cover {k : ℕ} (hk : 0 < k)
    (c : Fin k → ℝ) (n : Fin k → ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ 4 * k ^ 2 + 1 ∧
      (∀ u, u ∈ sparseTransitionBand c n r ↔ ∃ p ∈ S, u ∈ Icc p.1 p.2) ∧
      (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ≤ 128 * (k : ℝ) * (1 + r) ∧
        Icc p.1 p.2 ⊆ sparseTransitionBand c n r) := by
  classical
  let U := sparseTransitionBand c n r
  let F := KacLimitSet2611.connectedComponentsOfSet U
  let E (J : Set ℝ) : ℝ × ℝ := (sInf J, sSup J)
  have hCompact : IsCompact U := sparse_band_isCompact c n r
  have hF : F.Finite ∧ F.ncard ≤ 4 * k ^ 2 + 1 := sparse_band_components_finite_bound c n r
  have hProperty : ∀ J ∈ F, 1 ≤ (E J).1 ∧ (E J).1 ≤ (E J).2 ∧
      (E J).2 - (E J).1 ≤ 128 * (k : ℝ) * (1 + r) ∧ Icc (E J).1 (E J).2 ⊆ U := by
    rintro J ⟨x, hx, rfl⟩
    have hMin := compact_component_minimum hCompact hx
    have hMax := compact_component_maximum hCompact hx
    have hMinU := connectedComponentIn_subset U x hMin.1
    have hOrder := hMin.2 hMax.1
    have hIU : Icc (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) ⊆ U := by
      rw [← compact_component_eq_Icc hCompact hx]
      exact connectedComponentIn_subset U x
    refine ⟨hMinU.1, hOrder, ?_, hIU⟩
    exact sparseTanhProfile_interval_width hk c n hMinU.1 hOrder hr (fun z hz => (hIU hz).2)
  let S := hF.1.toFinset.image E
  refine ⟨S, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le).trans ((Set.ncard_eq_toFinset_card _ hF.1).symm.trans_le hF.2)
  · intro u
    constructor
    · intro hu
      let J := connectedComponentIn U u
      have hJ : J ∈ F := ⟨u, hu, rfl⟩
      refine ⟨E J, Finset.mem_image.mpr ⟨J, hF.1.mem_toFinset.mpr hJ, rfl⟩, ?_⟩
      exact ⟨(compact_component_minimum hCompact hu).2 (mem_connectedComponentIn hu),
        (compact_component_maximum hCompact hu).2 (mem_connectedComponentIn hu)⟩
    · rintro ⟨p, hp, hu⟩
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hp
      exact (hProperty J (hF.1.mem_toFinset.mp hJ)).2.2.2 hu
  · intro p hp
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hp
    exact hProperty J (hF.1.mem_toFinset.mp hJ)

theorem sparse_transition_cover_total_width {k : ℕ} (hk : 0 < k)
    (c : Fin k → ℝ) (n : Fin k → ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ S : Finset (ℝ × ℝ),
      (∀ u, u ∈ sparseTransitionBand c n r ↔ ∃ p ∈ S, u ∈ Icc p.1 p.2) ∧
      S.card ≤ 4 * k ^ 2 + 1 ∧
      (∑ p ∈ S, (p.2 - p.1)) ≤ 128 * (k : ℝ) * (4 * (k : ℝ) ^ 2 + 1) * (1 + r) := by
  obtain ⟨S, hCard, hCover, hIntervals⟩ := sparse_transition_interval_cover hk c n hr
  refine ⟨S, hCover, hCard, ?_⟩
  have hSum : (∑ p ∈ S, (p.2 - p.1)) ≤ (S.card : ℝ) * (128 * (k : ℝ) * (1 + r)) := by
    calc
      _ ≤ ∑ _p ∈ S, (128 * (k : ℝ) * (1 + r)) :=
        Finset.sum_le_sum (fun p hp => (hIntervals p hp).2.2.1)
      _ = _ := by simp
  have hCardReal : (S.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 + 1 := by exact_mod_cast hCard
  calc
    _ ≤ (S.card : ℝ) * (128 * (k : ℝ) * (1 + r)) := hSum
    _ ≤ (4 * (k : ℝ) ^ 2 + 1) * (128 * (k : ℝ) * (1 + r)) :=
      mul_le_mul_of_nonneg_right hCardReal (by positivity)
    _ = _ := by ring

end KacFiniteMomentLimitSet
