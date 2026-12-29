import KacFiniteMomentLimitSet.GeometricReferenceCharge
import KacLimitSet2611.WeightedDisjointVariableCharge

set_option autoImplicit false

open Set Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacFiniteMomentLimitSet

def signedDyadicCoefficientWindow (A B : ℝ) (w : Bool × ℕ → ℝ) (r : Bool × ℕ) : Set ℝ :=
  Ico (A * (2 : ℝ) ^ r.2 * w r) (B * (2 : ℝ) ^ r.2 * w r)

theorem signedDyadicCoefficientWindow_nonempty {A B : ℝ} (hab : A < B)
    (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r) (r : Bool × ℕ) :
    (signedDyadicCoefficientWindow A B w r).Nonempty :=
  Set.nonempty_Ico.mpr (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hab (by positivity)) (hw r))

theorem signedDyadicCoefficientWindow_overlap {A B : ℝ} (w : Bool × ℕ → ℝ) (r s : Bool × ℕ)
    (h : ¬ Disjoint (signedDyadicCoefficientWindow A B w r) (signedDyadicCoefficientWindow A B w s)) :
    A * (2 : ℝ) ^ r.2 * w r < B * (2 : ℝ) ^ s.2 * w s ∧
      A * (2 : ℝ) ^ s.2 * w s < B * (2 : ℝ) ^ r.2 * w r := by
  rw [Set.disjoint_left] at h
  push_neg at h
  obtain ⟨x, hxR, hxS⟩ := h
  exact ⟨hxR.1.trans_lt hxS.2, hxS.1.trans_lt hxR.2⟩

set_option maxHeartbeats 1400000 in
theorem signed_dyadic_window_charge
    (S : Finset (Bool × ℕ)) (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r)
    {A B : ℝ} (hA : 0 < A) (hab : A < B) (J : ℕ) (hJ : B ≤ A * (2 : ℝ) ^ J)
    (r : Bool × ℕ) :
    (∑ s ∈ S.filter (fun s =>
      ¬ Disjoint (signedDyadicCoefficientWindow A B w r) (signedDyadicCoefficientWindow A B w s) ∧ w s ≤ w r), w s) ≤
      (2 * (((2 * (J : ℝ) + 1) + (1 - (2 : ℝ)⁻¹)⁻¹))) * w r := by
  classical
  let T := S.filter (fun s =>
    ¬ Disjoint (signedDyadicCoefficientWindow A B w r) (signedDyadicCoefficientWindow A B w s) ∧ w s ≤ w r)
  let Tσ (σ : Bool) := T.filter (fun s => s.1 = σ)
  let Uσ (σ : Bool) := (Tσ σ).image Prod.snd
  let C := (2 * (J : ℝ) + 1) + (1 - (2 : ℝ)⁻¹)⁻¹
  have hb : 0 < B := hA.trans hab
  have hPair (σ : Bool) {u : ℕ} (hu : u ∈ Uσ σ) : (σ, u) ∈ T := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    have hsσ : s.1 = σ := (Finset.mem_filter.mp hs).2
    have he : s = (σ, s.2) := Prod.ext hsσ rfl
    rw [← he]
    exact (Finset.mem_filter.mp hs).1
  have hBound (σ : Bool) : (∑ u ∈ Uσ σ, w (σ, u)) ≤ C * w r := by
    apply sum_le_geometric_bounded_overlap_charge_reference (Uσ σ) (fun u => w (σ, u))
      (fun u => hw (σ, u)) hA (by norm_num : (1 : ℝ) < 2) J hJ r.2 (w r) (hw r)
    · intro u hu
      exact (Finset.mem_filter.mp (hPair σ hu)).2.2
    · intro u hu _
      have hT := (Finset.mem_filter.mp (hPair σ hu)).2
      have hCross := (signedDyadicCoefficientWindow_overlap w r (σ, u) hT.1).1
      exact hCross.trans_le (mul_le_mul_of_nonneg_left hT.2 (by positivity))
    · intro u hu
      exact (signedDyadicCoefficientWindow_overlap w r (σ, u) (Finset.mem_filter.mp (hPair σ hu)).2.1).2
  have hSum (σ : Bool) : (∑ s ∈ Tσ σ, w s) = ∑ u ∈ Uσ σ, w (σ, u) := by
    dsimp only [Uσ]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro s hs
      have hsσ := (Finset.mem_filter.mp hs).2
      have he : s = (σ, s.2) := Prod.ext hsσ rfl
      rw [← he]
    · intro s hs t ht he
      apply Prod.ext
      · exact (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm
      · exact he
  have hNot : T.filter (fun s => ¬s.1 = false) = Tσ true := by
    ext ⟨σ, u⟩
    cases σ <;> simp only [Tσ, Finset.mem_filter, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, and_true, and_false]
  have hSplit : (∑ s ∈ T, w s) = (∑ s ∈ Tσ false, w s) + ∑ s ∈ Tσ true, w s := by
    rw [← hNot]
    exact (Finset.sum_filter_add_sum_filter_not T (fun s => s.1 = false) w).symm
  change (∑ s ∈ T, w s) ≤ 2 * C * w r
  rw [hSplit, hSum false, hSum true]
  exact (add_le_add (hBound false) (hBound true)).trans_eq (by ring)

theorem signed_dyadic_fixed_window_charge
    (S : Finset (Bool × ℕ)) (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r) (r : Bool × ℕ) :
    (∑ s ∈ S.filter (fun s =>
      ¬ Disjoint (signedDyadicCoefficientWindow (1 / 64) 16 w r) (signedDyadicCoefficientWindow (1 / 64) 16 w s) ∧ w s ≤ w r), w s) ≤
        46 * w r := by
  have h := signed_dyadic_window_charge S w hw (by norm_num : (0 : ℝ) < 1 / 64)
    (by norm_num : (1 / 64 : ℝ) < 16) 10 (by norm_num : (16 : ℝ) ≤ (1 / 64) * 2 ^ 10) r
  norm_num at h
  exact h

end KacFiniteMomentLimitSet
