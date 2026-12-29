import KacFiniteMomentLimitSet.FilteredNodeGeometry
import KacFiniteMomentLimitSet.FilteredDimensionParameters
import KacFiniteMomentLimitSet.FilteredInverseEnvelope
import KacFiniteMomentLimitSet.FiniteFilteredLogJetCoercivity

set_option autoImplicit false

open Finset Polynomial KacLimitSet2611
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

noncomputable def filteredJetMatrixScale (t h η b γ : ℝ) : ℝ :=
  ((Real.sqrt (η * (b + 1)) * h / Real.sqrt t) * Real.exp (γ * h))⁻¹

theorem filteredJetMatrixScale_pos {t h η b γ : ℝ}
    (ht : 0 < t) (hh : 0 < h) (hη : 0 < η) (hb : 0 < b) :
    0 < filteredJetMatrixScale t h η b γ := by
  unfold filteredJetMatrixScale
  positivity

set_option maxHeartbeats 1600000 in
theorem admissible_filtered_logJet_blocks
    {t h a a₁ b η ε γ : ℝ}
    (ht : 0 < t) (htSmall : t ≤ 1 / 8) (hh : 1 ≤ h)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hab : a₁ < b) (hη : 0 < η)
    (hLarge : 8 ≤ η * h) (hε : ε ≤ η / 16) (hGap : 8 * η ≤ b - a₁)
    (hBase : 1 ≤ 16 * Real.exp 1 * b / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * b / η) + 9 * η ^ 2 / a₁ +
      (Real.log (1 + 4 * b) + 1) * ε ≤ γ)
    (E J : Finset ℕ)
    (hLoss : (E.card : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h)
    (hHoles : 2 * J.card + 8 ≤ ⌊t⁻¹⌋₊) :
    let d := ⌊η * h⌋₊
    let q := ⌈a₁ * h⌉₊
    let F := kacOriginJetSupport t a b h
    let P := finiteExponentFilter E
    let s := fun i : Fin d => filteredLogDerivativeScale P F t (q + i.val)
    ∃ m : ℕ, 0 < m ∧ 1 / 8 ≤ t * (m : ℝ) ∧
      ∃ v : Fin (2 * m) × Fin d → ℕ, Function.Injective v ∧
        (∀ p, v p ∈ F \ J) ∧
        ∀ r (z : Fin d → ℝ),
          (filteredJetMatrixScale t h η b γ) ^ 2 * (∑ j, (z j) ^ 2) ≤
            ∑ j, ((weightedLogJetBlock t q (fun j => v (r, j)) s
              (fun j => P.eval (v (r, j) : ℝ)) *ᵥ z) j) ^ 2 := by
  dsimp only
  let d := ⌊η * h⌋₊
  let q := ⌈a₁ * h⌉₊
  let ℓ := ⌊t⁻¹⌋₊
  let F := kacOriginJetSupport t a b h
  let R₀ := b * h / t
  let H := (d : ℝ) + 4 * (E.card : ℝ) + 2
  have hhPos : 0 < h := zero_lt_one.trans_le hh
  have hb : 0 < b := ha₁.trans hab
  obtain ⟨hd, hD, hD₁, hH, hGeom⟩ := admissible_filter_dimension_geometry
    hη hh hLarge hε hGap hLoss
  obtain ⟨hStepLo, hStepHi, m, hm, hM, v, hv, hMem, hDist, hSep, hNode, hOrder⟩ :=
    filtered_node_groups_in_log_support ht htSmall hh ha₁ ha hb E J d hGeom hHoles
  have hStep : 0 < t * (ℓ : ℝ) := lt_of_lt_of_le (by norm_num) hStepLo
  have hℓ : 0 < (ℓ : ℝ) := pos_of_mul_pos_right hStep ht.le
  have hR₀ : 0 < R₀ := div_pos (mul_pos hb hhPos) ht
  have hq : 0 < q := Nat.ceil_pos.mpr (mul_pos ha₁ hhPos)
  have hF : (F.card : ℝ) ≤ (b + 1) * h / t := by
    have hCard := card_kacOriginJetSupport_le (a := a) ht (mul_nonneg hb.le hhPos.le)
    have hOne : 1 ≤ h / t := (le_div_iff₀ ht).mpr (by linarith only [hh, htSmall])
    dsimp only [F]
    calc
      _ ≤ b * h / t + 1 := hCard
      _ ≤ b * h / t + h / t := add_le_add_right hOne _
      _ = _ := by ring
  have hFUpper (j : ℕ) (hj : j ∈ F) : (j : ℝ) ≤ R₀ := by
    have h := ((mem_kacOriginJetSupport ht j).mp hj).2.le
    exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using h)
  have hRatio : ((ℓ : ℝ) + 2 * R₀) / (ℓ : ℝ) ≤ (1 + 4 * b) * h := by
    apply (div_le_iff₀ hℓ).mpr
    have hB := mul_le_mul_of_nonneg_left hStepLo (show 0 ≤ 4 * b * h by positivity)
    have hBh : 2 * (b * h) ≤ (4 * b * h) * (t * (ℓ : ℝ)) := by
      nlinarith only [hB]
    have hR : 2 * R₀ ≤ (4 * b * h) * (ℓ : ℝ) := by
      apply (mul_le_mul_iff_left₀ ht).mp
      dsimp only [R₀]
      calc
        _ = 2 * (b * h) := by field_simp
        _ ≤ (4 * b * h) * (t * (ℓ : ℝ)) := hBh
        _ = _ := by ring
    have hℓH := mul_le_mul_of_nonneg_right hh hℓ.le
    nlinarith only [hR, hℓH]
  have hEnv := finite_filter_logJet_inverse_envelope hd E F ht hh hη ha₁
    (show 0 ≤ b + 1 by linarith only [hb]) (show 0 ≤ b * h by positivity)
    hStepLo (show 0 ≤ H by dsimp only [H]; positivity) hD hD₁
    (Nat.le_ceil (a₁ * h)) hF (le_refl (b * h)) hH hBase
    (le_refl (η * Real.log (16 * Real.exp 1 * b / η) + 9 * η ^ 2 / a₁))
    (show 1 ≤ 1 + 4 * b by linarith only [hb]) hR₀ hℓ hRatio hLoss
  have hEnv' : Real.sqrt (d : ℝ) *
      ((filterAmplitudeScale E R₀ /
        (filterAmplitudeScale E R₀ * ((ℓ : ℝ) / ((ℓ : ℝ) + 2 * R₀)) ^ E.card)) *
          kacLogJetInverseBound F q d (b * h) (t * (ℓ : ℝ)) H) ≤
      (Real.sqrt (η * (b + 1)) * h / Real.sqrt t) * Real.exp (γ * h) := by
    apply hEnv.trans
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hExponent hhPos.le)) (by positivity)
  refine ⟨m, hm, hM, v, hv, hMem, ?_⟩
  intro r z
  let K := (filterAmplitudeScale E R₀ /
    (filterAmplitudeScale E R₀ * ((ℓ : ℝ) / ((ℓ : ℝ) + 2 * R₀)) ^ E.card)) *
      kacLogJetInverseBound F q d (b * h) (t * (ℓ : ℝ)) H
  have hFPos : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨v (⟨0, by omega⟩, ⟨0, by omega⟩),
      (Finset.mem_sdiff.mp (hMem (⟨0, by omega⟩, ⟨0, by omega⟩))).1⟩)
  have hK : 0 < Real.sqrt (d : ℝ) * K := by
    have hdPos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega : 0 < d)
    have hA := filterAmplitudeScale_pos E hR₀
    have hPeak := Real.exp_pos (H ^ 2 / (q : ℝ))
    dsimp only [K, kacLogJetInverseBound]
    positivity
  have hScale : filteredJetMatrixScale t h η b γ ≤ (Real.sqrt (d : ℝ) * K)⁻¹ :=
    (inv_le_inv₀ (by positivity) hK).mpr hEnv'
  have hLower := finite_filter_separated_logJet_sqNorm_lower
    (by omega : 0 < d) hq ht E F (fun j => v (r, j))
    (fun j => (Finset.mem_sdiff.mp (hMem (r, j))).1)
    hStep hR₀ hℓ (hSep r) (fun j => hNode (r, j)) hOrder hFUpper
    (fun j => hDist (r, j)) z
  apply le_trans ?_ hLower
  apply mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (filteredJetMatrixScale_pos ht hhPos hη hb).le hScale 2)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end KacFiniteMomentLimitSet
