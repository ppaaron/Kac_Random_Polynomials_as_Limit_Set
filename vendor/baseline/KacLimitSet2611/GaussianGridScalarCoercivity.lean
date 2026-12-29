import KacLimitSet2611.GaussianGridWienerHopfApproximation
import KacLimitSet2611.WienerHopfKernelMinor
import KacLimitSet2611.RealMatrixCoercivity

/-! The scalar grid matrix inherits a uniform inverse bound from the positive
sampled Wiener–Hopf kernel once the mesh is sufficiently fine. -/

open Matrix Filter
open scoped Matrix BigOperators Topology

namespace KacLimitSet2611

noncomputable def gaussianGridScalarMatrix (L q : ℝ) (m : ℕ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  1+q • gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)

theorem eventually_gaussianGridScalarMatrix_coercive {L q : ℝ}
    (hL : 0 < L) (hq : 0 ≤ q) :
    ∀ᶠ m in atTop, ∀ v : Fin (m+1) → ℝ,
      (1/2:ℝ)*(euclideanVectorNorm v)^2 ≤ v ⬝ᵥ gaussianGridScalarMatrix L q m *ᵥ v := by
  let C := q*L*(1/Real.pi)
  have ht : Tendsto (fun m => C*gaussianGridStep 0 L m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_gaussianGridStep 0 L).const_mul C
  filter_upwards [(tendsto_order.mp ht).2 (1/2) (by norm_num)] with m hm
  let δ := gaussianGridStep 0 L m
  let x (i : Fin (m+1)) := gaussianGridPoint 0 L m i.val
  let J := whKernelMatrix (m+1) x
  let G := (q*δ) • J
  let R := gaussianGridScalarMatrix L q m
  let Δ := R-1-G
  have hδ := (gaussianGridStep_pos hL m).le
  have hδ' : δ ≠ 0 := (gaussianGridStep_pos hL m).ne'
  have hj : G.PosSemidef := (whKernelMatrix_posSemidef (m+1) x).smul (mul_nonneg hq hδ)
  have hqr : gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) =
      δ • gaussianNormalizedGridWienerHopfMatrix L m := by
    simp only [gaussianNormalizedGridWienerHopfMatrix, show gaussianGridStep 0 L m = δ from rfl,
      smul_smul, mul_inv_cancel₀ hδ', one_smul]
  have hΔ : ∀ i j, |Δ i j| ≤ q*δ*((1/Real.pi)*δ) := by
    intro i j
    have he : Δ i j = (q*δ)*(gaussianNormalizedGridWienerHopfMatrix L m i j-whDensity (x i-x j)) := by
      simp only [Δ, R, gaussianGridScalarMatrix, hqr, add_sub_cancel_left, G,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, whKernelMatrix, J]
      ring
    rw [he, abs_mul, abs_of_nonneg (mul_nonneg hq hδ)]
    exact mul_le_mul_of_nonneg_left (gaussianNormalizedGridWienerHopfMatrix_approx hL m i j)
      (mul_nonneg hq hδ)
  have hsize : q*δ*((1/Real.pi)*δ)*(Fintype.card (Fin (m+1)):ℝ) ≤ 1/2 := by
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    calc
      _ = (q*(δ*((m:ℝ)+1))*(1/Real.pi))*δ := by ring
      _ = C*δ := by rw [show δ*((m:ℝ)+1)=L from gaussianGridStep_mul_cells L m]
      _ ≤ _ := hm.le
  intro v
  have h := abs_quadratic_le_entry_bound Δ v (by positivity) hΔ
  have hd := h.trans (mul_le_mul_of_nonneg_right hsize (sq_nonneg _))
  have hv := (abs_le.mp hd).1
  have hp : 0 ≤ v ⬝ᵥ G *ᵥ v := by simpa only [star_trivial] using hj.dotProduct_mulVec_nonneg v
  have hr : R = 1+G+Δ := by dsimp only [Δ]; abel
  change _ ≤ v ⬝ᵥ R *ᵥ v
  rw [hr, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_add]
  have hnorm : v ⬝ᵥ v = (euclideanVectorNorm v)^2 := by
    rw [euclideanVectorNorm_sq]
    simp only [dotProduct, pow_two]
  rw [hnorm]
  linarith

end KacLimitSet2611
