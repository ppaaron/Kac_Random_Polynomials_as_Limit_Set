import KacLimitSet2611.MatrixBlockJointLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Matrix Finset KacLimitSet2611
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

noncomputable def linearCoefficientJet {d : ℕ} (b : Fin d → ℕ → ℝ)
    (D : Finset ℕ) (ξ : ℕ → ℝ) : Fin d → ℝ := fun i => ∑ j ∈ D, b i j * ξ j

theorem measureReal_linearCoefficientJet_box_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hξm : ∀ i, Measurable (ξ i))
    (v : Fin (2 * m) × Fin d → ℕ) (hv : Function.Injective v)
    (b : Fin d → ℕ → ℝ) (D : Finset ℕ) (hD : ∀ i j, v (i, j) ∈ D)
    {s r p ε : ℝ} (hs : 0 < s) (hr : 0 < r) (hp : 0 < p) (hp₁ : p ≤ 1) (hε : 0 < ε)
    (hNorm : ∀ i (z : Fin d → ℝ), s ^ 2 * (∑ j, (z j) ^ 2) ≤
      ∑ j, (((Matrix.of (fun j l : Fin d => b j (v (i, l)))) *ᵥ z) j) ^ 2)
    (hν : ∀ i a, (μ.map (ξ i)).real (Icc (a - r) (a + r)) ≤ 1 - p) (a : Fin d → ℝ) :
    μ.real {ω | ∀ j, |linearCoefficientJet b D (fun i => ξ i ω) j - a j| ≤ ε} ≤
      Real.exp (1 / 2) *
        ((20 / (1 - Real.exp (-(1 / 4 : ℝ)))) * (1 + Real.sqrt (d : ℝ) * ε / (s * r)) /
          Real.sqrt ((m : ℝ) * p)) ^ d := by
  let I := (Finset.univ : Finset (Fin (2 * m) × Fin d)).image v
  let S := D \ I
  let W (z : S → ℝ) (j : Fin d) := ∑ i : S, b j i * z i
  let X (ω : Ω) (i : Fin (2 * m)) (j : Fin d) := ξ (v (i, j)) ω
  let A (i : Fin (2 * m)) : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun j l => b j (v (i, l)))
  have hID : I ⊆ D := by
    intro i hi
    obtain ⟨⟨a, j⟩, _, rfl⟩ := Finset.mem_image.mp hi
    exact hD a j
  have hS (i : Fin (2 * m)) (j : Fin d) : v (i, j) ∉ S := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem v (Finset.mem_univ (i, j)))
  have hW : Measurable W := by
    apply measurable_pi_iff.mpr
    intro j
    exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)
  have he (ω : Ω) (j : Fin d) : linearCoefficientJet b D (fun i => ξ i ω) j =
      W (fun i : S => ξ i ω) j + matrixBlockSum A (X ω) j := by
    change ∑ i ∈ D, b j i * ξ i ω = _
    rw [← Finset.sum_sdiff hID]
    congr 1
    · exact (Finset.sum_coe_sort S (fun i => b j i * ξ i ω)).symm
    · unfold I
      rw [Finset.sum_image (g := v) (f := fun i : ℕ => b j i * ξ i ω) (fun _ _ _ _ he => hv he), Fintype.sum_prod_type]
      simp only [matrixBlockSum, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, A, X]
  have hρ : 0 < Real.sqrt (d : ℝ) * ε := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε
  refine (measureReal_mono ?_).trans
    (measureReal_matrixCoordinates_ball_le hm hξ hξm v hv S hS W hW A hs hr hp hp₁ hρ hNorm hν a)
  intro ω hω
  have hω' (j : Fin d) : |W (fun i : S => ξ i ω) j + matrixBlockSum A (X ω) j - a j| ≤ ε := by
    rw [← he]
    exact hω j
  change (∑ j : Fin d, (W (fun i : S => ξ i ω) j + matrixBlockSum A (X ω) j - a j) ^ 2) ≤ _
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    _ ≤ ∑ _j : Fin d, ε ^ 2 := Finset.sum_le_sum (fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hω' j) 2)
    _ = _ := by simp

end KacFiniteMomentLimitSet
