import Mathlib

/-! Basis-independent diagonal sums of positive rank-one series on real Hilbert spaces.
The basis index is arbitrary; no finite-dimensional trace is used. -/

open Filter Finset InnerProductSpace
open scoped Topology

namespace KacLimitSet2611

theorem hasSum_rankOne_diagonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (A : E →L[ℝ] E) (hA : HasSum (fun n => c • rankOne ℝ (u n) (u n)) A) (x : E) :
    HasSum (fun n => c*(inner ℝ (u n) x)^2) (inner ℝ (A x) x) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg hc (sq_nonneg _)) _).mpr
  have hcont : Continuous (fun B : E →L[ℝ] E => inner ℝ (B x) x) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have ht := (hcont.tendsto A).comp hA.tendsto_sum_nat
  simpa only [Function.comp_def, ContinuousLinearMap.sum_apply, sum_inner, ContinuousLinearMap.smul_apply,
    rankOne_apply, real_inner_smul_left, pow_two, mul_assoc] using ht

theorem hasSum_basis_rankOne_diagonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (b : HilbertBasis ι ℝ E) (u : E) (c : ℝ) :
    HasSum (fun i => c*(inner ℝ u (b i))^2) (c*‖u‖^2) := by
  convert (b.hasSum_inner_mul_inner u u).mul_left c using 1
  · ext i
    rw [show inner ℝ (b i) u = inner ℝ u (b i) from real_inner_comm _ _, pow_two]
  · rw [real_inner_self_eq_norm_sq]

/-- Absolute rank-one mass controls the diagonal series on every Hilbert basis,
and Parseval identifies its sum. The basis need not be finite or countable. -/
theorem hasSum_diagonal_of_positive_rankOne_series {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (b : HilbertBasis ι ℝ E)
    (u : ℕ → E) (hs : Summable (fun n => ‖u n‖^2)) (c : ℝ) (hc : 0 ≤ c)
    (A : E →L[ℝ] E) (hA : HasSum (fun n => c • rankOne ℝ (u n) (u n)) A) :
    HasSum (fun i => inner ℝ (A (b i)) (b i)) (c*(∑' n, ‖u n‖^2)) := by
  let a : ℕ × ι → ℝ := fun p => c*(inner ℝ (u p.1) (b p.2))^2
  have hrow : ∀ n, HasSum (fun i => a (n,i)) (c*‖u n‖^2) :=
    fun n => hasSum_basis_rankOne_diagonal b (u n) c
  have hp : Summable a := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg hc (sq_nonneg _))).mpr
    refine ⟨fun n => (hrow n).summable, ?_⟩
    exact (hs.mul_left c).congr (fun n => (hrow n).tsum_eq.symm)
  have hcol : ∀ i, HasSum (fun n => a (n,i)) (inner ℝ (A (b i)) (b i)) :=
    fun i => hasSum_rankOne_diagonal u c hc A hA (b i)
  have hd := hp.prod_symm.hasSum.prod_fiberwise hcol
  have he : (∑' p : ι × ℕ, a p.swap) = c*(∑' n, ‖u n‖^2) := by
    calc
      _ = ∑' i, ∑' n, a (n,i) := hp.prod_symm.tsum_prod
      _ = ∑' n, ∑' i, a (n,i) := hp.tsum_comm
      _ = ∑' n, c*‖u n‖^2 := tsum_congr (fun n => (hrow n).tsum_eq)
      _ = c*(∑' n, ‖u n‖^2) := (hs.hasSum.mul_left c).tsum_eq
  exact he ▸ hd

end KacLimitSet2611
