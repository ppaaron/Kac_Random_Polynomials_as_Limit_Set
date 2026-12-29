import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → ℝ}

/-- The sum need only converge absolutely in L¹. A fixed summand can be
paired against the series using independence off the diagonal. -/
theorem integral_series_mul_centered (hi : iIndepFun X P)
    (hm : ∀ i, MemLp (X i) 2 P)
    (hs : Summable (fun i => ∫ x, ‖X i x‖ ∂P))
    (i : ℕ) (h0 : (∫ x, X i x ∂P) = 0) :
    (∫ x, (∑' j, X j x) * X i x ∂P) = ∫ x, (X i x)^2 ∂P := by
  have ht : Summable (fun j => ∫ x, ‖X j x * X i x‖ ∂P) := by
    apply (hs.mul_right (∫ x, ‖X i x‖ ∂P)).congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop i] with j hj
    have he := (hi.indepFun hj.ne').comp (measurable_norm) (measurable_norm)
    simp_rw [norm_mul]
    exact (he.integral_mul_eq_mul_integral (hm j).1.norm (hm i).1.norm).symm
  have hmul (j : ℕ) : Integrable (fun x => X j x * X i x) P :=
    (hm j).integrable_mul (hm i)
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hmul ht, tsum_eq_single i]
  · simp [sq]
  · intro j hj
    have hh := (hi.indepFun hj).integral_mul_eq_mul_integral (hm j).1 (hm i).1
    simpa only [Pi.mul_apply, h0, mul_zero] using hh

theorem finite_projection (hi : iIndepFun X P)
    (hm : ∀ i, MemLp (X i) 2 P) (s : Finset ℕ)
    (h0 : ∀ i ∈ s, (∫ x, X i x ∂P) = 0) :
    (∫ x, (∑ j ∈ s, X j x)^2 ∂P) = ∑ j ∈ s, ∫ x, (X j x)^2 ∂P := by
  let S (x : Ω) := ∑ j ∈ s, X j x
  have hS : MemLp S 2 P := memLp_finset_sum s (fun i _ => hm i)
  have he (x : Ω) : S x ^ 2 = ∑ i ∈ s, S x * X i x := by
    rw [← Finset.mul_sum, sq]
  change (∫ x, S x ^ 2 ∂P) = _
  simp_rw [he]
  rw [integral_finset_sum s (f := fun i x => S x * X i x) (fun i _ => hS.integrable_mul (hm i))]
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [S, Finset.sum_mul]
  rw [integral_finset_sum s (f := fun j x => X j x * X i x) (fun j _ => (hm j).integrable_mul (hm i)), Finset.sum_eq_single_of_mem i hi']
  · simp [sq]
  · intro j _ hji
    have hh := (hi.indepFun hji).integral_mul_eq_mul_integral (hm j).1 (hm i).1
    simpa only [Pi.mul_apply, h0 i hi', mul_zero] using hh

theorem series_square_lower (hi : iIndepFun X P)
    (hm : ∀ i, MemLp (X i) 2 P) (hs : Summable (fun i => ∫ x, ‖X i x‖ ∂P))
    (hS : MemLp (fun x => ∑' i, X i x) 2 P) (s : Finset ℕ)
    (h0 : ∀ i ∈ s, (∫ x, X i x ∂P) = 0) :
    (∑ i ∈ s, ∫ x, (X i x)^2 ∂P) ≤ ∫ x, (∑' i, X i x)^2 ∂P := by
  let A (x : Ω) := ∑ j ∈ s, X j x
  let S (x : Ω) := ∑' j, X j x
  have hA : MemLp A 2 P := memLp_finset_sum s (fun i _ => hm i)
  have hcross : (∫ x, S x * A x ∂P) = ∑ i ∈ s, ∫ x, (X i x)^2 ∂P := by
    simp only [A, Finset.mul_sum]
    rw [integral_finset_sum s (f := fun i x => S x * X i x) (fun i _ => hS.integrable_mul (hm i))]
    exact Finset.sum_congr rfl fun i h => integral_series_mul_centered hi hm hs i (h0 i h)
  have hsq : (∫ x, A x ^ 2 ∂P) = _ := finite_projection hi hm s h0
  have hc : Integrable (fun x => S x * A x) P := hS.integrable_mul hA
  have hineq := integral_mono (hc.add hc) (hS.integrable_sq.add hA.integrable_sq)
    (fun x => by
      change S x * A x + S x * A x ≤ S x ^ 2 + A x ^ 2
      nlinarith [sq_nonneg (S x-A x)])
  simp only [Pi.add_apply] at hineq
  rw [integral_add hc hc, integral_add hS.integrable_sq hA.integrable_sq, hcross, hsq] at hineq
  linarith only [hineq]

end KacChapterSeven
