import KacFiniteMomentLimitSet.FilteredLogJetScale
import KacFiniteMomentLimitSet.FiniteExponentFilterBounds

set_option autoImplicit false

open Finset Polynomial KacLimitSet2611
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

theorem filtered_separated_logJet_sqNorm_lower
    {d q₀ : ℕ} (hd : 0 < d) (hq : 0 < q₀) {t : ℝ} (ht : 0 < t)
    (P : ℝ[X]) (F : Finset ℕ) (v : Fin d → ℕ) (hV : ∀ j, v j ∈ F)
    {step R H A Cₚ : ℝ} (hStep : 0 < step) (hA : 0 < A) (hP : 0 < Cₚ)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |t * (v i : ℝ) - t * (v j : ℝ)|)
    (hZ : ∀ j, (q₀ : ℝ) ≤ t * (v j : ℝ) ∧ t * (v j : ℝ) ≤ (q₀ : ℝ) + H ∧ t * (v j : ℝ) ≤ R)
    (hR : ∀ i : Fin d, ((q₀ + i.val : ℕ) : ℝ) ≤ R)
    (hPUpper : ∀ j ∈ F, |P.eval (j : ℝ)| ≤ A) (hPLower : ∀ j, Cₚ ≤ |P.eval (v j : ℝ)|)
    (z : Fin d → ℝ) :
    let s := fun i : Fin d => filteredLogDerivativeScale P F t (q₀ + i.val)
    let w := fun j : Fin d => P.eval (v j : ℝ)
    let K := (A / Cₚ) * kacLogJetInverseBound F q₀ d R step H
    ((Real.sqrt (d : ℝ) * K)⁻¹) ^ 2 * (∑ j, (z j) ^ 2) ≤
      ∑ j, ((weightedLogJetBlock t q₀ v s w *ᵥ z) j) ^ 2 := by
  let j₀ : Fin d := ⟨0, hd⟩
  have hjPos : 0 < v j₀ := by
    by_contra hj
    have hZero : v j₀ = 0 := by omega
    have h := (hZ j₀).1
    rw [hZero, Nat.cast_zero, mul_zero] at h
    exact (not_le_of_gt (Nat.cast_pos.mpr hq)) h
  have hPZero : P.eval (v j₀ : ℝ) ≠ 0 := abs_pos.mp (hP.trans_le (hPLower j₀))
  have hs (i : Fin d) : 0 < filteredLogDerivativeScale P F t (q₀ + i.val) :=
    filteredLogDerivativeScale_pos_of_mem (hV j₀) hjPos hPZero
  exact weighted_separated_logJet_sqNorm_lower hd hq ht F ⟨v j₀, hV j₀⟩ v
    (fun i => filteredLogDerivativeScale P F t (q₀ + i.val)) (fun j => P.eval (v j : ℝ)) hs
    hStep hA hP hSep hZ hR (fun i => pow_mul_filteredLogDerivativeScale_le_peak P F ht.le _ hA.le hPUpper) hPLower z

theorem finite_filter_separated_logJet_sqNorm_lower
    {d q₀ : ℕ} (hd : 0 < d) (hq : 0 < q₀) {t : ℝ} (ht : 0 < t)
    (E F : Finset ℕ) (v : Fin d → ℕ) (hV : ∀ j, v j ∈ F)
    {step R H R₀ δ : ℝ} (hStep : 0 < step) (hR₀ : 0 < R₀) (hδ : 0 < δ)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |t * (v i : ℝ) - t * (v j : ℝ)|)
    (hZ : ∀ j, (q₀ : ℝ) ≤ t * (v j : ℝ) ∧ t * (v j : ℝ) ≤ (q₀ : ℝ) + H ∧ t * (v j : ℝ) ≤ R)
    (hR : ∀ i : Fin d, ((q₀ + i.val : ℕ) : ℝ) ≤ R)
    (hFUpper : ∀ j ∈ F, (j : ℝ) ≤ R₀) (hDist : ∀ j, ∀ r ∈ E, δ ≤ |(v j : ℝ) - (r : ℝ)|)
    (z : Fin d → ℝ) :
    let P := finiteExponentFilter E
    let A := filterAmplitudeScale E R₀
    let Cₚ := A * (δ / (δ + 2 * R₀)) ^ E.card
    let s := fun i : Fin d => filteredLogDerivativeScale P F t (q₀ + i.val)
    let w := fun j : Fin d => P.eval (v j : ℝ)
    let K := (A / Cₚ) * kacLogJetInverseBound F q₀ d R step H
    ((Real.sqrt (d : ℝ) * K)⁻¹) ^ 2 * (∑ j, (z j) ^ 2) ≤
      ∑ j, ((weightedLogJetBlock t q₀ v s w *ᵥ z) j) ^ 2 := by
  have hA := filterAmplitudeScale_pos E hR₀
  have hCP : 0 < filterAmplitudeScale E R₀ * (δ / (δ + 2 * R₀)) ^ E.card := by positivity
  exact filtered_separated_logJet_sqNorm_lower hd hq ht (finiteExponentFilter E) F v hV
    hStep hA hCP hSep hZ hR
    (fun j hj => finiteExponentFilter_abs_le_scale E (Nat.cast_nonneg j) (hFUpper j hj))
    (fun j => finiteExponentFilter_abs_ge_scale E hR₀.le hδ (hFUpper _ (hV j)) (hDist j)) z

end KacFiniteMomentLimitSet
