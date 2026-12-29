import KacLimitSet2611.DeterminantBoundedRank
import KacLimitSet2611.RealMatrixCoercivity

/-! Entry and inverse-norm bounds for the small determinant produced
by the low-rank endpoint formula. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

theorem abs_det_low_rank_correction_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : Matrix ι ι ℝ) (U₁ U₂ : Matrix ι κ ℝ) (V₁ V₂ : Matrix κ ι ℝ)
    {L δ a b c d M : ℝ} (hδ : 0 ≤ δ) (hlen : δ*(Fintype.card ι:ℝ) = L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hu₁ : ∀ i j, |U₁ i j| ≤ a*δ) (hu₂ : ∀ i j, |U₂ i j| ≤ c)
    (hv₁ : ∀ i j, |V₁ i j| ≤ b) (hv₂ : ∀ i j, |V₂ i j| ≤ d*δ)
    (hR : ∀ v : ι → ℝ, euclideanVectorNorm (R⁻¹ *ᵥ v) ≤ M*euclideanVectorNorm v) :
    |(1+V₁*R⁻¹*U₁+V₂*U₂).det| ≤
      ((Fintype.card κ).factorial:ℝ)*(1+(M*a*b+c*d)*L)^(Fintype.card κ) := by
  apply abs_det_le_factorial_of_entries
  intro i j
  let v : ι → ℝ := fun l => V₁ i l
  let u : ι → ℝ := fun l => U₁ l j
  have h₁ : |(V₁*R⁻¹*U₁) i j| ≤ M*a*b*L := by
    rw [Matrix.mul_assoc]
    change |v ⬝ᵥ R⁻¹ *ᵥ u| ≤ _
    have hu := euclideanVectorNorm_le_of_entries u (mul_nonneg ha hδ) (fun l => hu₁ l j)
    have hv := euclideanVectorNorm_le_of_entries v hb (hv₁ i)
    calc
      _ ≤ euclideanVectorNorm v*euclideanVectorNorm (R⁻¹ *ᵥ u) :=
        abs_dotProduct_le_euclideanVectorNorm _ _
      _ ≤ (Real.sqrt (Fintype.card ι)*b)*(M*(Real.sqrt (Fintype.card ι)*(a*δ))) :=
        mul_le_mul hv ((hR u).trans (mul_le_mul_of_nonneg_left hu hM))
          (euclideanVectorNorm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (Real.sqrt (Fintype.card ι)*b)*(M*(Real.sqrt (Fintype.card ι)*(a*δ))) =
          (M*a*b)*(δ*(Real.sqrt (Fintype.card ι))^2) by ring,
          Real.sq_sqrt (Nat.cast_nonneg _),hlen]
  have h₂ : |(V₂*U₂) i j| ≤ c*d*L := by
    rw [Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, d*δ*c := Finset.sum_le_sum (fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (hv₂ i l) (hu₂ l j) (abs_nonneg _) (mul_nonneg hd hδ))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [show (Fintype.card ι:ℝ)*(d*δ*c) = c*d*(δ*(Fintype.card ι:ℝ)) by ring,hlen]
  have h₀ : |(1 : Matrix κ κ ℝ) i j| ≤ 1 := by rw [one_apply]; split <;> norm_num
  simp only [Matrix.add_apply]
  calc
    _ ≤ 1+M*a*b*L+c*d*L := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)
    _ = _ := by ring

end KacLimitSet2611
