import KacLimitSet2611.SechFeature

/-! The actual feature series in a real Hilbert space, with its exact covariance kernel. -/

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

theorem summable_abs_sechFeature (u : ℝ) : Summable (fun n => |sechFeature n u|) := by
  have h := (summable_geometric_of_lt_one (abs_nonneg (Real.tanh u))
    (Real.abs_tanh_lt_one u)).mul_left (Real.cosh u)⁻¹
  simpa only [sechFeature, abs_mul, abs_pow,
    abs_of_pos (inv_pos.mpr (Real.cosh_pos u))] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def sechHilbertPartial (G : ℕ → H) (N : ℕ) (u : ℝ) : H :=
  ∑ n ∈ range N, sechFeature n u • G n

noncomputable def sechHilbertSeries (G : ℕ → H) (u : ℝ) : H :=
  ∑' n, sechFeature n u • G n

theorem summable_sechHilbertSeries (G : ℕ → H) (hG : ∀ n, ‖G n‖ ≤ 1) (u : ℝ) :
    Summable (fun n => sechFeature n u • G n) := by
  apply (summable_abs_sechFeature u).of_norm_bounded
  intro n
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hG n)

theorem tendsto_sechHilbertPartial (G : ℕ → H) (hG : Orthonormal ℝ G) (u : ℝ) :
    Tendsto (fun N => sechHilbertPartial G N u) atTop (𝓝 (sechHilbertSeries G u)) :=
  (summable_sechHilbertSeries G (fun n => (hG.norm_eq_one n).le) u).hasSum.tendsto_sum_nat

omit [CompleteSpace H] in
theorem inner_sechHilbertPartial (G : ℕ → H) (hG : Orthonormal ℝ G) (N : ℕ) (u v : ℝ) :
    ⟪sechHilbertPartial G N u, sechHilbertPartial G N v⟫ = sechSection N u v := by
  simpa only [sechHilbertPartial, sechSection, conj_trivial] using
    hG.inner_sum (fun n => sechFeature n u) (fun n => sechFeature n v) (range N)

theorem inner_sechHilbertSeries (G : ℕ → H) (hG : Orthonormal ℝ G) (u v : ℝ) :
    ⟪sechHilbertSeries G u, sechHilbertSeries G v⟫ = (Real.cosh (u-v))⁻¹ := by
  have h := (tendsto_sechHilbertPartial G hG u).inner (𝕜 := ℝ)
    (tendsto_sechHilbertPartial G hG v)
  simp_rw [inner_sechHilbertPartial G hG] at h
  exact tendsto_nhds_unique h (tendsto_sechSection u v)

theorem norm_sechHilbertSeries (G : ℕ → H) (hG : Orthonormal ℝ G) (u : ℝ) :
    ‖sechHilbertSeries G u‖ = 1 := by
  have h := inner_sechHilbertSeries G hG u u
  simp only [sub_self, Real.cosh_zero, inv_one, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (sechHilbertSeries G u)]

theorem inner_sechHilbertSeries_eq_zero (G : ℕ → H) (hG : Orthonormal ℝ G)
    (a : H) (ha : ∀ n, ⟪a,G n⟫ = 0) (u : ℝ) : ⟪a,sechHilbertSeries G u⟫ = 0 := by
  have h : Tendsto (fun N => ⟪a,sechHilbertPartial G N u⟫) atTop
      (𝓝 ⟪a,sechHilbertSeries G u⟫) :=
    tendsto_const_nhds.inner (tendsto_sechHilbertPartial G hG u)
  have he : ∀ N, ⟪a,sechHilbertPartial G N u⟫ = 0 := by
    intro N
    simp [sechHilbertPartial, inner_sum, inner_smul_right, ha]
  simp_rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end KacLimitSet2611
