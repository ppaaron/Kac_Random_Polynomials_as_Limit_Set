import KacFiniteMomentLimitSet.FilteredLogJetScale

set_option autoImplicit false

open Finset Polynomial KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1000000 in
theorem filtered_log_scale_lower_from_nodes
    {r q : ℕ} (hq : 0 < q) {t H C : ℝ} (ht : 0 < t) (hH : 0 ≤ H) (hC : 0 < C)
    (P : ℝ[X]) (F : Finset ℕ) (u : Fin r → ℕ) (hu : Function.Injective u)
    (hMem : ∀ j, u j ∈ F)
    (hNode : ∀ j, (q : ℝ) ≤ t * (u j : ℝ) ∧ t * (u j : ℝ) ≤ (q : ℝ) + H)
    (hCol : ∀ j, C ≤ |P.eval (u j : ℝ)|) :
    Real.sqrt (r : ℝ) * (C * kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ)))) ≤
      t ^ q * filteredLogDerivativeScale P F t q := by
  classical
  let B := C * kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ)))
  let w (i : ℕ) := t ^ q * (P.eval (i : ℝ) * kacLogDerivativeWeight t q i)
  have hPeakPos := kacLogDerivativePeak_pos q
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hqReal : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hTerm (j : Fin r) : B ≤ |w (u j)| := by
    have hNodePos : 0 ≤ t * (u j : ℝ) := hqReal.le.trans (hNode j).1
    have hDelta : (t * (u j : ℝ) - (q : ℝ)) ^ 2 ≤ H ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (hNode j).1) (by linarith only [(hNode j).2]) 2
    have hExp := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hDelta hqReal.le))
    have hPeak : kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ))) ≤
        (t * (u j : ℝ)) ^ q * Real.exp (-t * (u j : ℝ)) :=
      (mul_le_mul_of_nonneg_left hExp (kacLogDerivativePeak_pos q).le).trans
        (by simpa only [neg_mul] using logDerivativePeak_mul_exp_sq_le hq (hNode j).1)
    have hWeight : t ^ q * kacLogDerivativeWeight t q (u j) =
        (t * (u j : ℝ)) ^ q * Real.exp (-t * (u j : ℝ)) := by
      rw [kacLogDerivativeWeight, mul_pow]
      ring
    have hWeightNonneg : 0 ≤ t ^ q * kacLogDerivativeWeight t q (u j) := by
      rw [hWeight]
      positivity
    calc
      _ = C * (kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ)))) := by dsimp only [B]; ring
      _ ≤ |P.eval (u j : ℝ)| * (t ^ q * kacLogDerivativeWeight t q (u j)) :=
        mul_le_mul (hCol j) (by simpa only [hWeight] using hPeak)
          (mul_nonneg hPeakPos.le (Real.exp_pos _).le) (abs_nonneg _)
      _ = _ := by
        dsimp only [w]
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le _)]
        have hWt : 0 ≤ kacLogDerivativeWeight t q (u j) := by unfold kacLogDerivativeWeight; positivity
        rw [abs_of_nonneg hWt]
        ring
  let S := (Finset.univ : Finset (Fin r)).image u
  have hS : S ⊆ F := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hMem j
  have hSum : (r : ℝ) * B ^ 2 ≤ ∑ i ∈ F, w i ^ 2 := by
    calc
      _ = ∑ _j : Fin r, B ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin r, w (u j) ^ 2 := Finset.sum_le_sum (fun j _ => by
        have h := pow_le_pow_left₀ hB (hTerm j) 2
        simpa only [sq_abs] using h)
      _ = ∑ i ∈ S, w i ^ 2 := by
        dsimp only [S]
        exact (Finset.sum_image (s := Finset.univ) (g := u) (f := fun i : ℕ => w i ^ 2) (fun i _ j _ h => hu h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hB)
    (mul_nonneg (pow_nonneg ht.le _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  have hEq : (t ^ q * filteredLogDerivativeScale P F t q) ^ 2 = ∑ i ∈ F, w i ^ 2 := by
    dsimp only [filteredLogDerivativeScale, w]
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (r : ℝ) * B ^ 2 ≤ (t ^ q * filteredLogDerivativeScale P F t q) ^ 2
  rw [hEq]
  exact hSum

end KacFiniteMomentLimitSet
