import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem bounded_count_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {X : Ω → ℕ} {t : ℝ}
    (hx : Measurable X) (hn : ∀ x, X x ≤ N)
    (he : ∀ j : ℕ, P.real {x | j ≤ X x} ≤
      128 * Real.exp ((N:ℝ) * Real.log 2 - t*j)) :
    Integrable (fun x => Real.exp (t*(X x:ℝ))) P ∧
      cgf (fun x => (X x:ℝ)) P t ≤ 2*N+128 := by
  let E := fun j : ℕ => {x | j ≤ X x}
  have hm (j : ℕ) : MeasurableSet (E j) := measurableSet_le measurable_const hx
  let Y := fun j : ℕ => (E j).indicator (fun _ => Real.exp (t*j))
  have hi (j : ℕ) : Integrable (Y j) P := (integrable_const _).indicator (hm j)
  have hY := integrable_finset_sum (Finset.range (N+1)) (fun j _ => hi j)
  have hy (x : Ω) : Real.exp (t*(X x:ℝ)) ≤ ∑ j ∈ Finset.range (N+1), Y j x := by
    have hh : Y (X x) x = Real.exp (t*(X x:ℝ)) := indicator_of_mem (show x ∈ E (X x) from le_refl (X x)) _
    rw [← hh]
    exact Finset.single_le_sum (f:=fun j => Y j x)
      (fun j _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn x)))
  have hv : Integrable (fun x => Real.exp (t*(X x:ℝ))) P := by
    refine hY.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hy x
  refine ⟨hv,?_⟩
  unfold cgf
  apply (Real.log_le_iff_le_exp (mgf_pos' (NeZero.ne _) hv)).mpr
  refine (integral_mono hv hY hy).trans ?_
  rw [integral_finset_sum _ (fun j _ => hi j)]
  calc
    _ ≤ ∑ _j ∈ Finset.range (N+1), 128 * Real.exp ((N:ℝ) * Real.log 2) := by
      apply Finset.sum_le_sum
      intro j _
      unfold Y
      rw [integral_indicator_const _ (hm j), smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (he j) (Real.exp_pos (t*j)).le).trans_eq
        (by rw [mul_assoc,←Real.exp_add,sub_add_cancel])
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
      calc
        _ ≤ Real.exp N * (Real.exp 128 * Real.exp ((N:ℝ) * Real.log 2)) :=
          mul_le_mul (Real.add_one_le_exp _) (mul_le_mul_of_nonneg_right
            (by linarith only [Real.add_one_le_exp 128]) (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.exp_add,←Real.exp_add, Real.exp_le_exp]
          nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) N)]

end KacChapterSeven
