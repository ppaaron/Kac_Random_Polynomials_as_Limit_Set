import KacFiniteMomentLimitSet.GridIntervalPacking

set_option autoImplicit false

open Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem signed_log_lattice_card_le (F : Finset (Bool × ℕ)) {L p q : ℝ}
    (hL : 0 < L) (hpq : p ≤ q)
    (hBounds : ∀ r ∈ F, p ≤ L * (r.2 : ℝ) ∧ L * (r.2 : ℝ) ≤ q) :
    (F.card : ℝ) ≤ 2 * ((q - p) / L + 2) := by
  classical
  let S (σ : Bool) := F.filter (fun r => r.1 = σ)
  have hOne (σ : Bool) : ((S σ).card : ℝ) ≤ (q - p) / L + 2 := by
    let J : Finset ℕ := (S σ).image Prod.snd
    have hInjective : Set.InjOn Prod.snd (S σ : Set (Bool × ℕ)) := by
      intro r hr s hs hEq
      apply Prod.ext
      · exact ((Finset.mem_filter.mp hr).2).trans ((Finset.mem_filter.mp hs).2).symm
      · exact hEq
    have hCard : J.card = (S σ).card := Finset.card_image_of_injOn hInjective
    have hJ : ∀ j ∈ J, (0 : ℝ) + L * (j : ℝ) ≤ q + 0 ∧ p - 0 ≤ 0 + L * (j : ℝ) + L := by
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      have h := hBounds r (Finset.mem_filter.mp hr).1
      exact ⟨by linarith only [h.2], by linarith only [h.1, hL]⟩
    have h := real_grid_cell_indices_card_le hL (by norm_num : (0 : ℝ) ≤ 0) hpq J hJ
    rw [hCard] at h
    simpa only [mul_zero, add_zero] using h
  have hCard : F.card = ∑ σ : Bool, (S σ).card :=
    Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.univ) (f := Prod.fst)
      (fun _ _ => Finset.mem_univ _)
  have hCardReal : (F.card : ℝ) = ∑ σ : Bool, ((S σ).card : ℝ) := by exact_mod_cast hCard
  rw [hCardReal]
  calc
    _ ≤ ∑ _σ : Bool, ((q - p) / L + 2) := Finset.sum_le_sum (fun σ _ => hOne σ)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]

theorem signed_dyadic_annulus_band_card
    (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ) {a ℓ v c : ℝ}
    (ha : 0 < a) (hℓ : 0 ≤ ℓ) (hv : 0 < v)
    (hLower : ∀ r ∈ F, v ≤ h r) (hUpper : ∀ r ∈ F, h r < 2 * v)
    (hFilter : ∀ r ∈ F, a * h r * (1 + |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ) :
    (F.card : ℝ) ≤ (6 + 4 / Real.log 2) * ℓ / (a * v) := by
  classical
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hF : F.Nonempty
  · let M := ℓ / (a * v)
    have hAv : 0 < a * v := mul_pos ha hv
    have hM : 1 ≤ M := by
      obtain ⟨r, hr⟩ := hF
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLower r hr) ha.le)
        (show (0 : ℝ) ≤ 1 + |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)| by positivity)
      apply (le_div_iff₀ hAv).mpr
      have hAbs := abs_nonneg (c - (r.2 : ℝ) * Real.log 2 - Real.log (h r))
      nlinarith only [hh.trans (hFilter r hr), hAbs, hAv]
    have hBounds (r : Bool × ℕ) (hr : r ∈ F) :
        c - Real.log v - Real.log 2 - M ≤ Real.log 2 * (r.2 : ℝ) ∧
          Real.log 2 * (r.2 : ℝ) ≤ c - Real.log v + M := by
      have hHPos : 0 < h r := hv.trans_le (hLower r hr)
      have hLo := Real.log_le_log hv (hLower r hr)
      have hHi := Real.log_le_log hHPos (hUpper r hr).le
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hv.ne'] at hHi
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLower r hr) ha.le)
        (show (0 : ℝ) ≤ 1 + |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)| by positivity)
      have hAbs : |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)| ≤ M := by
        have hOne : 1 + |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)| ≤ M :=
          (le_div_iff₀ hAv).mpr (by nlinarith only [hh.trans (hFilter r hr)])
        linarith only [hOne]
      have hAbsBounds := abs_le.mp hAbs
      constructor <;> nlinarith only [hLo, hHi, hAbsBounds.1, hAbsBounds.2]
    have hCard := signed_log_lattice_card_le F hLogTwo
      (show c - Real.log v - Real.log 2 - M ≤ c - Real.log v + M by linarith only [hM, hLogTwo]) hBounds
    have hRatio : 2 * ((c - Real.log v + M - (c - Real.log v - Real.log 2 - M)) / Real.log 2 + 2) =
        6 + 4 * M / Real.log 2 := by field_simp <;> ring
    rw [hRatio] at hCard
    have hLast : 6 + 4 * M / Real.log 2 ≤ (6 + 4 / Real.log 2) * M := by
      have hSix := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 6)
      calc
        _ ≤ 6 * M + 4 * M / Real.log 2 := by linarith only [hSix]
        _ = _ := by ring
    calc
      _ ≤ (6 + 4 / Real.log 2) * M := hCard.trans hLast
      _ = _ := by dsimp only [M]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
    positivity

end KacFiniteMomentLimitSet
