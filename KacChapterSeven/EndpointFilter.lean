import KacChapterSeven.TranslatedOffset

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def endpointFilter (n : ℕ) (c : Path) (h : ℕ) :=
  (Finset.range (n+1)).filter fun i => (h:ℝ)/8 < c i

theorem RowOffsets.filter_cost {m b a c : Path} {B : ℝ} {n : ℕ}
    (ho : RowOffsets m b a c B n) (h : ℕ) :
    ((endpointFilter n c h).card:ℝ)*((h:ℝ)/8) ≤ B*Real.log n := by
  rw [←nsmul_eq_mul,←Finset.sum_const]
  exact (Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => ho.cost i)).trans
      ho.total)

theorem RowOffsets.translated_remainder {m b a c : Path} {L B t σ : ℝ}
    {n h q : ℕ} {F : Finset ℕ} (ho : RowOffsets m b a c B n)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hσ : |σ| = 1) (hn : 3 ≤ n)
    (hh : 2048*(L+1)^2 ≤ h) (hc : 64*Real.log (256*B) ≤ h)
    (hl : 32*Real.log (Real.log n) ≤ h) (ht : t*n ≤ h/4) (hk : LayerKernel (endpointFilter n c h) F t h q) :
    ∀ x ∈ Icc t (t+t/1024),
      ‖∑ i ∈ Finset.range (n+1), (translateRow t (fun j => σ^j*a j) i:ℂ) *
        filteredHighDerivativeKernel (endpointFilter n c h) F t h q i (x:ℂ)‖ ≤
        Real.exp (-(h:ℝ)/32)*scaleSD m b t⁻¹ := by
  intro x hx
  have hs := scaleSD_pos (all_scales hp (by linarith)) b t⁻¹
  let C := 4*((h:ℝ)+1)*Real.exp (-3*h/32)*scaleSD m b t⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  rw [translate_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=C*∑ j ∈ Finset.range (n+1), c j)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases he : j ∈ endpointFilter n c h
    · have hj' := filteredHighDerivativeKernel_zero_on_filter
        _ F t h q he (x:ℂ)
      rw [highPolynomial_eval,Complex.ofReal_eq_zero] at hj'
      rw [translated_damping,hj',zero_mul,zero_mul,abs_zero]
      exact mul_nonneg hC (ho.cost j)
    have h' : c j ≤ (h:ℝ)/8 := le_of_not_gt fun hh => he (Finset.mem_filter.mpr ⟨hj,hh⟩)
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact translated_offset hp hL hh hσ (ho.size j) (ho.cost j) h'
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjn) hk.pos.le).trans ht) hk hx.1
  · apply (mul_le_mul_of_nonneg_left ho.total hC).trans
    unfold C
    rw [mul_right_comm _ (scaleSD m b t⁻¹)]
    exact mul_le_mul_of_nonneg_right (early_absorb ho.pos
      (zero_lt_one.trans_le (row_depth hn).1) hc hl) hs.le

end KacChapterSeven
