import KacFiniteMomentLimitSet.WeightedSeparatedLogJet
import KacLimitSet2611.TransposeSquareNormLower

set_option autoImplicit false

open Finset Matrix KacLimitSet2611
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

theorem square_matrix_lower_of_transpose_coordinate_bound
    {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    {K : ℝ} (hK : 0 < K)
    (hCoord : ∀ u : Fin d → ℝ, ∀ i,
      |u i| ≤ K * Real.sqrt (∑ j, ((A.transpose *ᵥ u) j) ^ 2)) (z : Fin d → ℝ) :
    ((Real.sqrt (d : ℝ) * K)⁻¹) ^ 2 * (∑ j, (z j) ^ 2) ≤ ∑ j, ((A *ᵥ z) j) ^ 2 := by
  apply sqNorm_lower_of_transpose_lower A hA _ z
  intro u
  let W := ∑ j, ((A.transpose *ᵥ u) j) ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hEach (i : Fin d) : (u i) ^ 2 ≤ K ^ 2 * W := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hCoord u i) 2
    change |u i| ^ 2 ≤ (K * Real.sqrt W) ^ 2 at h
    rwa [sq_abs, mul_pow, Real.sq_sqrt hW] at h
  have hSum : (∑ i, (u i) ^ 2) ≤ (d : ℝ) * (K ^ 2 * W) := by
    exact (Finset.sum_le_sum (fun i _ => hEach i)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  apply (mul_le_mul_of_nonneg_left hSum (sq_nonneg ((Real.sqrt (d : ℝ) * K)⁻¹))).trans_eq
  have hdPos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [inv_pow, mul_pow, Real.sq_sqrt hdPos.le]
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
theorem weighted_separated_logJet_sqNorm_lower
    {d q₀ : ℕ} (hd : 0 < d) (hq : 0 < q₀) {t : ℝ} (ht : 0 < t)
    (F : Finset ℕ) (hF : F.Nonempty) (v : Fin d → ℕ) (s w : Fin d → ℝ) (hs : ∀ i, 0 < s i)
    {step R H Cₙ Cₚ : ℝ} (hStep : 0 < step) (hN : 0 < Cₙ) (hP : 0 < Cₚ)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |t * (v i : ℝ) - t * (v j : ℝ)|)
    (hZ : ∀ j, (q₀ : ℝ) ≤ t * (v j : ℝ) ∧ t * (v j : ℝ) ≤ (q₀ : ℝ) + H ∧ t * (v j : ℝ) ≤ R)
    (hR : ∀ i : Fin d, ((q₀ + i.val : ℕ) : ℝ) ≤ R)
    (hNorm : ∀ i, t ^ (q₀ + i.val) * s i ≤ Cₙ * Real.sqrt (F.card : ℝ) * kacLogDerivativePeak (q₀ + i.val))
    (hCol : ∀ j, Cₚ ≤ |w j|) (z : Fin d → ℝ) :
    let K := (Cₙ / Cₚ) * kacLogJetInverseBound F q₀ d R step H
    ((Real.sqrt (d : ℝ) * K)⁻¹) ^ 2 * (∑ j, (z j) ^ 2) ≤
      ∑ j, ((weightedLogJetBlock t q₀ v s w *ᵥ z) j) ^ 2 := by
  let A := weightedLogJetBlock t q₀ v s w
  let K := (Cₙ / Cₚ) * kacLogJetInverseBound F q₀ d R step H
  have hRPos : 0 < R := (Nat.cast_pos.mpr (hq.trans_le (Nat.le_add_right q₀ 0))).trans_le (hR ⟨0, hd⟩)
  have hFPos : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hK : 0 < K := by dsimp only [K, kacLogJetInverseBound]; positivity
  have hv : Function.Injective v := by
    intro i j hij
    apply separated_nodes_injective (fun r => t * (v r : ℝ)) hStep hSep
    exact congrArg (fun n : ℕ => t * (n : ℝ)) hij
  have hvZero (i : Fin d) : v i ≠ 0 := by
    intro hZero
    have h := (hZ i).1
    rw [hZero, Nat.cast_zero, mul_zero] at h
    exact (not_le_of_gt (Nat.cast_pos.mpr hq)) h
  have hwZero (i : Fin d) : w i ≠ 0 := (abs_pos.mp (hP.trans_le (hCol i)))
  have hA : A.det ≠ 0 := by
    dsimp only [A]
    rw [weightedLogJetBlock_eq_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (kacLogJetBlock_det_ne_zero ht.ne' q₀ v s hv hvZero (fun i => (hs i).ne'))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hwZero i))
  apply square_matrix_lower_of_transpose_coordinate_bound hd A hA hK _ z
  intro u i
  let W := ∑ j, ((A.transpose *ᵥ u) j) ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0 ≤ Real.sqrt W := Real.sqrt_nonneg _
  have hBound (j : Fin d) : |((A.transpose *ᵥ u) j)| ≤ Real.sqrt W := by
    apply (sq_le_sq₀ (abs_nonneg _) hD).mp
    rw [sq_abs, Real.sq_sqrt hW]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h := weighted_separated_logJet_coordinate_bound hq ht F v s w u hs hStep hD hN hP
    hSep hZ hR hNorm hCol hBound i
  exact h.trans_eq (by dsimp only [K, W]; ring)

end KacFiniteMomentLimitSet
