import KacLimitSet2611.GaussianGridSymmetry
import KacLimitSet2611.GaussianGridScalarCoercivity

/-! The scalar grid spectrum lies below one and exceeds a negative error
of the order of the mesh. The error has a summable bound across the spectrum
for each fixed window. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

theorem gaussianDiscreteWienerHopfMatrix_uniform_hermitian (L : ℝ) (m : ℕ) :
    (gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact gaussianDiscreteWienerHopfMatrix_uniform_symmetric L m

private theorem quadratic_le_of_nonneg_double_substochastic {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hR : ∀ i, (∑ j, A i j) ≤ 1) (hC : ∀ j, (∑ i, A i j) ≤ 1) (v : ι → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ (euclideanVectorNorm v)^2 := by
  rw [euclideanVectorNorm_sq]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  have h₁ : (∑ i : ι, ∑ j : ι, A i j*(v i)^2) ≤ ∑ l : ι, (v l)^2 := by
    simp only [← Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hR i) (sq_nonneg (v i))
  have h₂ : (∑ i : ι, ∑ j : ι, A i j*(v j)^2) ≤ ∑ l : ι, (v l)^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hC j) (sq_nonneg (v j))
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, A i j*(((v i)^2+(v j)^2)/2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [show v i*(A i j*v j) = A i j*(v i*v j) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (v i-v j)]) (hA i j)
    _ = ((∑ i : ι, ∑ j : ι, A i j*(v i)^2)+(∑ i : ι, ∑ j : ι, A i j*(v j)^2))/2 := by
      simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

private theorem gaussianGrid_quadratic_lower {L : ℝ} (hL : 0 < L) (m : ℕ)
    (v : Fin (m+1) → ℝ) :
    -(L*gaussianGridStep 0 L m/Real.pi)*(euclideanVectorNorm v)^2 ≤
      v ⬝ᵥ gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) *ᵥ v := by
  let δ := gaussianGridStep 0 L m
  let Q := gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)
  let J := δ • whKernelMatrix (m+1) (fun i => gaussianGridPoint 0 L m i.val)
  let Δ := Q-J
  have hδ := gaussianGridStep_pos hL m
  have hj : J.PosSemidef := (whKernelMatrix_posSemidef _ _).smul hδ.le
  have hJ : 0 ≤ v ⬝ᵥ J *ᵥ v := by simpa only [star_trivial] using hj.dotProduct_mulVec_nonneg v
  have hQ : Q = δ • gaussianNormalizedGridWienerHopfMatrix L m := by
    simp only [Q, δ, gaussianNormalizedGridWienerHopfMatrix, smul_smul,
      mul_inv_cancel₀ hδ.ne', one_smul]
  have hd (i j : Fin (m+1)) : |Δ i j| ≤ δ*((1/Real.pi)*δ) := by
    change |(Q-J) i j| ≤ _
    rw [hQ, Matrix.sub_apply]
    change |δ*gaussianNormalizedGridWienerHopfMatrix L m i j -
      δ*whDensity (gaussianGridPoint 0 L m i.val-gaussianGridPoint 0 L m j.val)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (gaussianNormalizedGridWienerHopfMatrix_approx hL m i j) hδ.le
  have h := abs_quadratic_le_entry_bound Δ v (by positivity : 0 ≤ δ*((1/Real.pi)*δ)) hd
  have he : δ*((1/Real.pi)*δ)*(Fintype.card (Fin (m+1)):ℝ) = L*δ/Real.pi := by
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    rw [show δ*(1/Real.pi*δ)*((m:ℝ)+1) = (δ*((m:ℝ)+1))*δ/Real.pi by ring,
      gaussianGridStep_mul_cells L m]
  rw [he] at h
  have hv := (abs_le.mp h).1
  have hm : Q = J+Δ := by dsimp only [Δ]; abel
  change -(L*δ/Real.pi)*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ Q *ᵥ v
  rw [hm, Matrix.add_mulVec, dotProduct_add]
  linarith

noncomputable def gaussianGridEigenvalue (L : ℝ) (m : ℕ) (i : Fin (m+1)) : ℝ :=
  (gaussianDiscreteWienerHopfMatrix_uniform_hermitian L m).eigenvalues i

theorem gaussianGrid_eigenvalues_bounds {L : ℝ} (hL : 0 < L) (m : ℕ) (i : Fin (m+1)) :
    -(L*gaussianGridStep 0 L m/Real.pi) ≤ gaussianGridEigenvalue L m i ∧
      gaussianGridEigenvalue L m i ≤ 1 := by
  let Q := gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)
  let H := gaussianDiscreteWienerHopfMatrix_uniform_hermitian L m
  let v : Fin (m+1) → ℝ := H.eigenvectorBasis i
  have h := H.eigenvalues_eq i
  change H.eigenvalues i = (v ⬝ᵥ Q *ᵥ v) at h
  have hv : euclideanVectorNorm v = 1 := by
    change ‖WithLp.toLp 2 (WithLp.ofLp (H.eigenvectorBasis i))‖ = 1
    rw [WithLp.toLp_ofLp]
    exact H.eigenvectorBasis.orthonormal.1 i
  have hlo := gaussianGrid_quadratic_lower hL m v
  have hhi := quadratic_le_of_nonneg_double_substochastic Q
    (gaussianDiscreteWienerHopfMatrix_uniform_nonneg hL.le m)
    (gaussianDiscreteWienerHopfMatrix_uniform_row_le_one hL.le m)
    (gaussianDiscreteWienerHopfMatrix_uniform_column_le_one hL.le m) v
  rw [hv, one_pow, mul_one] at hlo
  rw [hv, one_pow] at hhi
  change _ ≤ H.eigenvalues i ∧ H.eigenvalues i ≤ _
  rw [h]
  exact ⟨hlo,hhi⟩

theorem gaussianGrid_trace_le {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).trace ≤ L/Real.pi := by
  let δ := gaussianGridStep 0 L m
  let Q := gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)
  have hδ := gaussianGridStep_pos hL m
  have hQ : Q = δ • gaussianNormalizedGridWienerHopfMatrix L m := by
    simp only [Q, δ, gaussianNormalizedGridWienerHopfMatrix, smul_smul,
      mul_inv_cancel₀ hδ.ne', one_smul]
  change Q.trace ≤ _
  rw [hQ, Matrix.trace]
  calc
    _ ≤ ∑ _ : Fin (m+1), δ*(1/Real.pi) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (gaussianNormalizedGridWienerHopfMatrix_abs_le hL m i i)) hδ.le)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [show ((m:ℝ)+1)*(δ*(1/Real.pi)) = (δ*((m:ℝ)+1))/Real.pi by ring,
        gaussianGridStep_mul_cells L m]

end KacLimitSet2611
