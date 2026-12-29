import KacChapterSeven.RowLaplace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem row_upper_tail {m b : Path} (hm : ∀ i, 2 ≤ m i)
    {c : Path} (hc : ∀ j, |c j| = 1) {r : ℕ → ℕ} {s : Finset ℕ} {D : ℝ}
    (hd : 0 < D) (hb : ∀ j ∈ s, ∀ i < r j, |b i| ≤ D)
    (hv : rowVariance m b r s ≤ D^2) (u : ℝ) :
    (tableLaw m).real {w | rowMean m b c r s + 2*D*(u+1) ≤ rowSum b c r s w} ≤
      Real.exp (-u) := by
  letI := table_probability hm
  let t := 1/(2*D)
  have ht : 0 < t := by unfold t; positivity
  have h : t*(2*D) = 1 := one_div_mul_cancel (by positivity)
  obtain ⟨hi,hu⟩ := row_laplace hm hc r s (t:=t) (b:=b) (by
    intro j hj i hi
    rw [abs_of_pos ht]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb j hj i hi) (by norm_num)) ht.le) h.le)
  apply (measure_ge_le_exp_mul_mgf _ ht.le hi).trans
  apply (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*t^2 by positivity)
  have h₂ := congrArg (fun x : ℝ => x^2) h
  have h₃ := congrArg (fun x : ℝ => x*(u+1)) h
  dsimp only at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem row_deviation {m b : Path} (hm : ∀ i, 2 ≤ m i)
    {c : Path} (hc : ∀ j, |c j| = 1) {r : ℕ → ℕ} {s : Finset ℕ} {D : ℝ}
    (hd : 0 < D) (hb : ∀ j ∈ s, ∀ i < r j, |b i| ≤ D)
    (hv : rowVariance m b r s ≤ D^2) (u : ℝ) :
    (tableLaw m).real {w | 2*D*(u+1) ≤ |rowSum b c r s w - rowMean m b c r s|} ≤
      2*Real.exp (-u) := by
  letI := table_probability hm
  have hc' : ∀ j, |(-c) j| = 1 := fun j => by rw [Pi.neg_apply,abs_neg,hc]
  rw [two_mul (Real.exp _)]
  apply le_trans _ (add_le_add (row_upper_tail hm hc hd hb hv u)
    (row_upper_tail hm hc' hd hb hv u))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro w hw
  change 2*D*(u+1) ≤ |rowSum b c r s w - rowMean m b c r s| at hw
  rw [le_abs] at hw
  rcases hw with h | h
  · left
    exact le_sub_iff_add_le'.mp h
  · right
    simp only [mem_setOf_eq,rowSum,rowMean,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    unfold rowSum rowMean at h
    linarith only [h]

end KacChapterSeven
