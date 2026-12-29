import Mathlib

/-! Euclidean estimates for a real matrix with a uniformly positive quadratic
form, including a bound for its inverse. -/

open Matrix
open scoped Matrix BigOperators InnerProductSpace

namespace KacLimitSet2611

noncomputable def euclideanVectorNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖

theorem euclideanVectorNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ euclideanVectorNorm v := norm_nonneg _

theorem euclideanVectorNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclideanVectorNorm v ^ 2 = ∑ i, (v i)^2 := EuclideanSpace.real_norm_sq_eq _

theorem euclideanVectorNorm_le_of_entries {ι : Type*} [Fintype ι] (v : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |v i| ≤ C) :
    euclideanVectorNorm v ≤ Real.sqrt (Fintype.card ι)*C := by
  apply (sq_le_sq₀ (euclideanVectorNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp
  rw [euclideanVectorNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : ι, C^2 := Finset.sum_le_sum (fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
    _ = _ := by simp

theorem abs_dotProduct_le_euclideanVectorNorm {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    |v ⬝ᵥ w| ≤ euclideanVectorNorm v*euclideanVectorNorm w := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 w : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)
  have he : ⟪(WithLp.toLp 2 w : EuclideanSpace ℝ ι), WithLp.toLp 2 v⟫_ℝ = v ⬝ᵥ w := by
    change v ⬝ᵥ star w = _
    rw [star_trivial]
  rw [he] at h
  simpa only [euclideanVectorNorm, mul_comm] using h

private theorem abs_sum_entries_sq_le {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i, |v i|)^2 ≤ (Fintype.card ι:ℝ)*(euclideanVectorNorm v)^2 := by
  let a := fun i => |v i|
  let e : ι → ℝ := fun _ => 1
  have hc := abs_dotProduct_le_euclideanVectorNorm e a
  have he : e ⬝ᵥ a = ∑ i, |v i| := by simp [dotProduct,e,a]
  rw [he, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hc
  have h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg (v _)) hc 2
  rw [mul_pow, euclideanVectorNorm_sq e, euclideanVectorNorm_sq a] at h
  simpa only [e,a,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← euclideanVectorNorm_sq v] using h

theorem abs_quadratic_le_entry_bound {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (v : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    |v ⬝ᵥ A *ᵥ v| ≤ C*(Fintype.card ι:ℝ)*(euclideanVectorNorm v)^2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, C * |v i| * |v j| := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |v i| * (C * |v j|) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    _ = C*(∑ i, |v i|)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sum_entries_sq_le v) hC

theorem matrix_isUnit_det_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : ι → ℝ, c*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ A *ᵥ v) :
    IsUnit A.det := by
  apply (Matrix.isUnit_iff_isUnit_det A).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  have hv : A *ᵥ (v-w) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  have hn := hA (v-w)
  rw [hv, dotProduct_zero] at hn
  have hs : euclideanVectorNorm (v-w) = 0 := by
    have hh : (euclideanVectorNorm (v-w))^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hn hc
    nlinarith
  have hz : (WithLp.toLp 2 (v-w) : EuclideanSpace ℝ ι) = 0 := norm_eq_zero.mp hs
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hz)

theorem norm_inv_mulVec_le_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hdet : IsUnit A.det) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : ι → ℝ, c*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ A *ᵥ v)
    (v : ι → ℝ) : euclideanVectorNorm (A⁻¹ *ᵥ v) ≤ euclideanVectorNorm v/c := by
  let w := A⁻¹ *ᵥ v
  have hw : A *ᵥ w = v := by
    rw [show w = A⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have h := hA w
  rw [hw] at h
  have hb := h.trans ((le_abs_self _).trans (abs_dotProduct_le_euclideanVectorNorm w v))
  by_cases h0 : euclideanVectorNorm w = 0
  · rw [show euclideanVectorNorm (A⁻¹ *ᵥ v) = 0 from h0]
    exact div_nonneg (euclideanVectorNorm_nonneg _) hc.le
  · have hp := lt_of_le_of_ne (euclideanVectorNorm_nonneg w) (Ne.symm h0)
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_right _ hp
    nlinarith [hb]

end KacLimitSet2611
