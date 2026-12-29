import Mathlib

/-! Rectangular determinant expansion and integration of independent matrix columns. -/

open Matrix MeasureTheory Finset Equiv

namespace KacLimitSet2611

/-- An ordered-tuple form of the rectangular determinant expansion.
Repeated column choices automatically contribute zero, so no injectivity assumption is needed. -/
theorem det_rectangular_ordered_expansion {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    (A*B).det = ∑ p : ι → κ, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [Finset.sum_mul, Matrix.submatrix_apply, id_eq, prod_mul_distrib, mul_assoc]

theorem integrable_columnwise_det {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] [Fintype ι] [DecidableEq ι]
    (F g : ι → X → ℝ) (h : ∀ i j, Integrable (fun t => F i t*g j t) μ) :
    Integrable (fun x : ι → X => Matrix.det (fun (i j : ι) => F i (x j)*g j (x j)))
      (Measure.pi (fun _ : ι => μ)) := by
  simp only [Matrix.det_apply']
  apply integrable_finset_sum
  intro σ _
  exact (Integrable.fintype_prod (fun i => h (σ i) i)).const_mul _

/-- Each integration variable occurs in exactly one column; finite Fubini and
determinant multilinearity identify the integral without a limit-exchange premise. -/
theorem integral_columnwise_det {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] [Fintype ι] [DecidableEq ι]
    (F g : ι → X → ℝ) (h : ∀ i j, Integrable (fun t => F i t*g j t) μ) :
    (∫ x : ι → X, Matrix.det (fun (i j : ι) => F i (x j)*g j (x j))
      ∂Measure.pi (fun _ : ι => μ)) =
      Matrix.det (fun (i j : ι) => ∫ t, F i t*g j t ∂μ) := by
  simp only [Matrix.det_apply']
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro σ _
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (fun i t => F (σ i) t*g i t)
  · intro σ _
    exact (Integrable.fintype_prod (fun i => h (σ i) i)).const_mul _

end KacLimitSet2611
