import KacChapterSeven.CharWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def charClose (μ ν : Measure E) (δ : ℝ) : Prop :=
  ∀ t, ‖charFun μ t - charFun ν t‖ ≤ δ * (8 * ‖t‖^3 + ‖t‖^2)

theorem charClose_of_array {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : (∫ x, x ∂ν) = 0) (hs : (∫ x, x ^ 2 ∂ν) = 1)
    (hi : Integrable (fun x => |x|^3) ν)
    {V : (ℕ → ℝ) → E} (hV : Measurable V)
    {v : ℕ → E} (ha : ∀ᵐ w ∂gaussianCoefficientMeasure, HasSum (fun i => w i • v i) (V w))
    {δ B : ℝ} {S : Finset ℕ}
    (hB : ∀ i, ‖v i‖ ≤ B)
    (hδ : (third ν + third (gaussianReal 0 1)) * B ≤ δ)
    (he : ∑ i ∈ S, ‖v i‖^2 ≤ 2)
    (ht : ∀ n, ∑ i ∈ Finset.range n \ S, ‖v i‖^2 ≤ δ) :
    charClose ((iidCoefficientMeasure ν).map (vectorSum v S))
      (gaussianCoefficientMeasure.map V) δ := by
  intro t
  rw [char_vectorSum]
  apply le_of_tendsto ((tendsto_const_nhds.sub (char_map_limit hV ha t)).norm)
  filter_upwards [eventually_gt_atTop (S.sup id)] with n hn
  have hS : S ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hn)
  refine (char_product_bound hm hs hi hS (fun i => ⟪v i,t⟫)).trans ?_
  have h₁ := third_nonneg ν
  have h₂ := third_nonneg (gaussianReal 0 1)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [mul_add δ]
  apply add_le_add
  · have he' : ∑ i ∈ S, |⟪v i,t⟫|^3 ≤ 2 * (B*‖t‖^3) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ B*‖t‖^3))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ (‖v i‖*‖t‖)^3 := by gcongr; exact abs_real_inner_le_norm _ _
        _ = ‖v i‖^2*(‖v i‖*‖t‖^3) := by ring
        _ ≤ _ := by gcongr; exact hB i
    apply le_trans (mul_le_mul_of_nonneg_left he' (by positivity))
    convert mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ 8*‖t‖^3) using 1
    ring
  · apply le_trans _ (mul_le_mul_of_nonneg_right (ht n) (sq_nonneg _))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_pow,← sq_abs ⟪v i,t⟫]
      gcongr
      exact abs_real_inner_le_norm _ _

end KacChapterSeven
