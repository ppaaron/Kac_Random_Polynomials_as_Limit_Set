import KacLimitSet2611.EndpointRankCorrection
import KacLimitSet2611.RealMatrixCoercivity

/-! A polynomial upper bound for the two-dimensional endpoint determinant. -/

open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

private noncomputable def endpointRowConstant (p : ℝ) := 1 + |p-1| * (2/Real.pi)

private noncomputable def endpointColumnConstant (p : ℝ) := (2*p^2+|p*(p-1)|)*(2/Real.pi)

noncomputable def endpointDeterminantConstant (p : ℝ) : ℝ :=
    2*(1+2*endpointRowConstant p*endpointColumnConstant p+(2/Real.pi)*|p|)^2

theorem endpointDeterminantConstant_pos (p : ℝ) : 0 < endpointDeterminantConstant p := by
  unfold endpointDeterminantConstant endpointRowConstant endpointColumnConstant
  positivity

theorem abs_endpointCorrection_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p L δ : ℝ) (hδ : 0 ≤ δ) (hlen : δ*(Fintype.card ι:ℝ) = L)
    (R S : Matrix ι ι ℝ) (g h : ι → ℝ)
    (hg : ∀ i, |g i| ≤ (2/Real.pi)*δ) (hh : ∀ i, |h i| ≤ (2/Real.pi)*δ)
    (hS : ∀ i j, |S i j| ≤ 1)
    (hR : ∀ v : ι → ℝ, euclideanVectorNorm (R⁻¹ *ᵥ v) ≤ 2*euclideanVectorNorm v) :
    |(1+endpointUpdateV₁ p g S * R⁻¹ * endpointUpdateU₁ p g h +
      endpointUpdateV₂ g*endpointUpdateU₂ p).det| ≤ endpointDeterminantConstant p*(1+L)^4 := by
  let A := endpointRowConstant p
  let B := endpointColumnConstant p
  let K := 1+2*A*B+(2/Real.pi)*|p|
  let U₁ := endpointUpdateU₁ p g h
  let U₂ := endpointUpdateU₂ (ι := ι) p
  let V₁ := endpointUpdateV₁ p g S
  let V₂ := endpointUpdateV₂ g
  have hL : 0 ≤ L := hlen ▸ mul_nonneg hδ (Nat.cast_nonneg _)
  have hA : 0 ≤ A := by dsimp only [A, endpointRowConstant]; positivity
  have hB : 0 ≤ B := by dsimp only [B, endpointColumnConstant]; positivity
  have hvec (i : ι) : |(g ᵥ* S) i| ≤ (2/Real.pi)*L := by
    rw [vecMul, dotProduct]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, (2/Real.pi)*δ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul (hg j) (hS j i) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← hlen]
        ring
  have hv₁ (j : Fin 2) (i : ι) : |V₁ j i| ≤ A*(1+L) := by
    simp only [V₁, endpointUpdateV₁, Matrix.of_apply]
    have he : 1 + |p-1| * ((2/Real.pi)*L) ≤ A*(1+L) := by
      dsimp only [A, endpointRowConstant]
      nlinarith [mul_nonneg (abs_nonneg (p-1)) (show 0 ≤ 2/Real.pi by positivity)]
    split
    · rw [abs_one]
      exact (le_add_of_nonneg_right (by positivity)).trans he
    · rw [abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hvec i) (abs_nonneg _)).trans
        ((le_add_of_nonneg_left zero_le_one).trans he)
  have hu₁ (i : ι) (j : Fin 2) : |U₁ i j| ≤ B*δ := by
    simp only [U₁, endpointUpdateU₁, Matrix.of_apply]
    split
    · calc
        _ ≤ |-p^2*g i| + |p*(p-1)*h i| := abs_sub _ _
        _ ≤ p^2*((2/Real.pi)*δ) + |p*(p-1)| * ((2/Real.pi)*δ) := by
          simp only [abs_mul, abs_neg, abs_pow, sq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left (hg i) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (hh i) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        _ ≤ _ := by
          dsimp only [B, endpointColumnConstant]
          nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ (2/Real.pi)*δ by positivity)]
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg p)]
      calc
        _ ≤ p^2*((2/Real.pi)*δ+(2/Real.pi)*δ) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hh i) (hg i))) (sq_nonneg _)
        _ ≤ _ := by
          dsimp only [B, endpointColumnConstant]
          nlinarith [mul_nonneg (abs_nonneg (p*(p-1))) (show 0 ≤ (2/Real.pi)*δ by positivity)]
  have hu₂ (i : ι) (j : Fin 2) : |U₂ i j| ≤ |p| := by
    by_cases hj : j=0 <;> simp [U₂, endpointUpdateU₂, hj]
  have hv₂ (j : Fin 2) (i : ι) : |V₂ j i| ≤ (2/Real.pi)*δ := by
    by_cases hj : j=0 <;> simp [V₂, endpointUpdateV₂, hj, hg, mul_nonneg (by positivity : 0 ≤ 2/Real.pi) hδ]
  have hprod₁ (i j : Fin 2) : |(V₁*R⁻¹*U₁) i j| ≤ 2*A*B*L*(1+L) := by
    let a (l : ι) := V₁ i l
    let b (l : ι) := U₁ l j
    have he : (V₁*R⁻¹*U₁) i j = a ⬝ᵥ R⁻¹ *ᵥ b := by rw [Matrix.mul_assoc]; rfl
    rw [he]
    have ha := euclideanVectorNorm_le_of_entries a (mul_nonneg hA (by positivity)) (hv₁ i)
    have hb := euclideanVectorNorm_le_of_entries b (mul_nonneg hB hδ) (fun l => hu₁ l j)
    calc
      _ ≤ euclideanVectorNorm a*euclideanVectorNorm (R⁻¹ *ᵥ b) :=
        abs_dotProduct_le_euclideanVectorNorm _ _
      _ ≤ (Real.sqrt (Fintype.card ι)*(A*(1+L)))*(2*(Real.sqrt (Fintype.card ι)*(B*δ))) :=
        mul_le_mul ha ((hR b).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
          (euclideanVectorNorm_nonneg _) (by positivity)
      _ = _ := by
        calc
          _ = 2*A*B*(δ*(Real.sqrt (Fintype.card ι))^2)*(1+L) := by ring
          _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _), hlen]
  have hprod₂ (i j : Fin 2) : |(V₂*U₂) i j| ≤ (2/Real.pi) * |p| * L := by
    rw [mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, (2/Real.pi)*δ*|p| := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        exact mul_le_mul (hv₂ i l) (hu₂ l j) (abs_nonneg _) (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← hlen]
        ring
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1+V₁*R⁻¹*U₁+V₂*U₂
  have hm (i j : Fin 2) : |M i j| ≤ K*(1+L)^2 := by
    have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
      simp only [one_apply]
      split <;> norm_num
    have hbound : 1+2*A*B*L*(1+L)+(2/Real.pi) * |p| * L ≤ K*(1+L)^2 := by
      have he : L*(1+L) ≤ (1+L)^2 := by nlinarith [sq_nonneg L]
      have hef : L ≤ (1+L)^2 := by nlinarith [sq_nonneg L]
      have hl : 1 ≤ (1+L)^2 := by nlinarith [sq_nonneg L]
      dsimp only [K]
      nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*A*B by positivity),
        mul_le_mul_of_nonneg_left hef (show 0 ≤ (2/Real.pi)*|p| by positivity)]
    simp only [M, add_apply]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 (hprod₁ i j)))
      (hprod₂ i j)) |>.trans hbound
  change |M.det| ≤ _
  rw [det_fin_two]
  apply (abs_sub _ _).trans
  simp only [abs_mul]
  have hk : 0 ≤ K*(1+L)^2 := by dsimp only [K]; positivity
  have hle := add_le_add
    (mul_le_mul (hm 0 0) (hm 1 1) (abs_nonneg _) hk)
    (mul_le_mul (hm 0 1) (hm 1 0) (abs_nonneg _) hk)
  apply hle.trans_eq
  change _ = 2*K^2*(1+L)^4
  ring

end KacLimitSet2611
