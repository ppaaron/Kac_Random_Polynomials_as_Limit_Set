import KacChapterSeven.TableEntries

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def flagCost (t : ℝ) (m c : ℕ × ℕ → ℝ) (i : ℕ × ℕ) :=
  1/m i*(Real.exp (t*c i)-1)

theorem flag_exponential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : Path} (hm : ∀ i, 2 ≤ m i)
    {Z : ℕ × ℕ → Ω → ℝ} (hi : iIndepFun Z P)
    (hl : ∀ i, MeasurePreserving (Z i) P (activation (m i.1)))
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (t : ℝ) :
    Integrable (fun x => Real.exp (t*(∑ i ∈ s, c i*Z i x))) P ∧
    mgf (fun x => ∑ i ∈ s, c i*Z i x) P t ≤
      Real.exp (∑ i ∈ s, flagCost t (fun j => m j.1) c i) := by
  let Y (i : ℕ × ℕ) (x : Ω) := c i * Z i x
  let f (i : ℕ × ℕ) (z : ℝ) := Real.exp (t*(c i*z))
  have hy : iIndepFun Y P := hi.comp (fun i x => c i*x) (fun _ => measurable_const.mul measurable_id)
  have hy' (i : ℕ × ℕ) : Measurable (Y i) := measurable_const.mul (hl i).measurable
  have hint (i : ℕ × ℕ) (_ : i ∈ s) : Integrable (fun x => Real.exp (t*Y i x)) P :=
    (hl i).integrable_comp_of_integrable (activation_integrable _ (f i))
  have hv (i : ℕ × ℕ) :
      mgf (Y i) P t ≤ Real.exp (flagCost t (fun j => m j.1) c i) := by
    have he := integral_map (μ:=P) (hl i).measurable.aemeasurable
      (show AEStronglyMeasurable (f i) (P.map (Z i)) by unfold f; fun_prop)
    rw [(hl i).map_eq,activation_integral (hm _)] at he
    change (∫ x, f i (Z i x) ∂P) ≤ _
    rw [←he]
    apply le_trans _ (Real.add_one_le_exp _)
    simp only [flagCost,f,mul_one,mul_zero,Real.exp_zero]
    exact le_of_eq (by ring)
  rw [show (fun x => ∑ i ∈ s, c i*Z i x) = ∑ i ∈ s, Y i from
    funext (fun x => (Finset.sum_apply x s Y).symm)]
  refine ⟨?_,?_⟩
  · simpa only [Finset.sum_apply,Y] using hy.integrable_exp_mul_sum hy' hint
  rw [hy.mgf_sum hy',Real.exp_sum]
  exact Finset.prod_le_prod (fun i h => (mgf_pos (hint i h)).le) (fun i _ => hv i)

theorem weighted_marks {m : Path} (hm : ∀ i, 2 ≤ m i)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    (tableLaw m).real {w | u ≤ ∑ i ∈ s, c i*flagAt i w} ≤
      Real.exp (-t*u+∑ i ∈ s, flagCost t (fun j => m j.1) c i) := by
  letI := table_probability hm
  obtain ⟨hi,hb⟩ := flag_exponential hm (flag_independent hm) (flag_law hm) s c t
  rw [Real.exp_add]
  exact (measure_ge_le_exp_mul_mgf u ht hi).trans
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

end KacChapterSeven
