import KacFiniteMomentLimitSet.SignedDyadicWindowCharge

set_option autoImplicit false

open Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exists_signed_dyadic_disjoint_windows
    (S : Finset (Bool × ℕ)) (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r) :
    ∃ U ⊆ S, (↑U : Set (Bool × ℕ)).Pairwise (fun r s =>
      Disjoint (signedDyadicCoefficientWindow (1 / 64) 16 w r)
        (signedDyadicCoefficientWindow (1 / 64) 16 w s)) ∧
      (∑ r ∈ S, w r) ≤ 46 * ∑ r ∈ U, w r := by
  classical
  let bad (r s : Bool × ℕ) := ¬ Disjoint
    (signedDyadicCoefficientWindow (1 / 64) 16 w r)
    (signedDyadicCoefficientWindow (1 / 64) 16 w s)
  have hrefl (r : Bool × ℕ) : bad r r := by
    obtain ⟨x, hx⟩ := signedDyadicCoefficientWindow_nonempty
      (by norm_num : (1 / 64 : ℝ) < 16) w hw r
    intro hd
    exact Set.disjoint_left.mp hd hx hx
  have hsymm : Symmetric bad := fun _ _ h hd => h hd.symm
  obtain ⟨U, hUS, hU, hMass⟩ := exists_pairwise_selected_with_total_charge S bad
    hrefl hsymm w (fun r => 46 * w r) (fun r => (hw r).le)
    (fun r _ => signed_dyadic_fixed_window_charge S w hw r)
  refine ⟨U, hUS, ?_, ?_⟩
  · intro r hr s hs hne
    exact Classical.not_not.mp (hU hr hs hne)
  · simpa only [← Finset.mul_sum] using hMass

theorem signedDyadicCoefficientWindow_lower_mem {A B : ℝ} (hab : A < B)
    (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r) (r : Bool × ℕ) :
    A * (2 : ℝ) ^ r.2 * w r ∈ signedDyadicCoefficientWindow A B w r := by
  exact ⟨le_rfl, mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hab (by positivity)) (hw r)⟩

theorem signedDyadicCoefficientWindow_disjoint_order {A B : ℝ} (hab : A < B)
    (w : Bool × ℕ → ℝ) (hw : ∀ r, 0 < w r) (r s : Bool × ℕ)
    (hd : Disjoint (signedDyadicCoefficientWindow A B w r) (signedDyadicCoefficientWindow A B w s))
    (hl : A * (2 : ℝ) ^ r.2 * w r ≤ A * (2 : ℝ) ^ s.2 * w s) :
    B * (2 : ℝ) ^ r.2 * w r ≤ A * (2 : ℝ) ^ s.2 * w s := by
  by_contra! h
  exact Set.disjoint_left.mp hd ⟨hl, h⟩
    (signedDyadicCoefficientWindow_lower_mem hab w hw s)

end KacFiniteMomentLimitSet
