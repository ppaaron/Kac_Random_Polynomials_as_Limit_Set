import KacChapterSeven.PairFeatures
import KacLimitSet2611.GaussianRestartError
import KacLimitSet2611.WienerHopfRate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem sech_envelope {u p : ℝ} (hu : p ≤ |u|) (i : ℕ) :
    |sechFeature i u| ≤ 2*Real.exp (-p) := by
  rw [sechFeature,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr (Real.cosh_pos u)),Real.exp_neg]
  apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀
    (abs_nonneg _) (Real.abs_tanh_lt_one u).le))
  have he : Real.exp p ≤ 2*Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr hu,Real.exp_pos (-|u|)]
  have h₁ := Real.cosh_pos u
  have h₂ := Real.exp_pos p
  field_simp
  linarith

theorem tanh_decay {u q C : ℝ} {N : ℕ} (hu : |u| ≤ q) (hC : C ≤ N*Real.exp (-2*q)) :
    |Real.tanh u| ^ N ≤ Real.exp (-C) := by
  have hh := (abs_tanh_le_one_sub_exp hu).trans (Real.one_sub_le_exp_neg _)
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) hh N)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith

theorem sech_initial {u p : ℝ} (hu : p ≤ |u|) (M : ℕ) :
    ∑ i ∈ Finset.range M, sechFeature i u ^ 2 ≤ M * (2*Real.exp (-p))^2 := by
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range M) (fun i _ =>
      show sechFeature i u ^ 2 ≤ (2*Real.exp (-p))^2 by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (sech_envelope hu i) _))

theorem sech_final {u q C : ℝ} {N : ℕ} (hu : |u| ≤ q) (hC : C ≤ N*Real.exp (-2*q))
    (n : ℕ) : ∑ i ∈ Finset.Ico N n, sechFeature i u ^ 2 ≤ Real.exp (-C) ^ 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hh (i : ℕ) : sechFeature (N+i) u ^ 2 = (sechFeature i u)^2 * (|Real.tanh u| ^ N)^2 := by
    rw [Nat.add_comm,sechFeature_add,mul_pow, ← abs_pow,sq_abs]
  simp_rw [hh,← Finset.sum_mul]
  exact (mul_le_of_le_one_left (sq_nonneg _) (sech_energy _ _)).trans
    (pow_le_pow_left₀ (by positivity) (tanh_decay hu hC) _)

theorem sech_missing {u p q C : ℝ} {N : ℕ} (hp : p ≤ |u|) (hq : |u| ≤ q)
    (hC : C ≤ N*Real.exp (-2*q)) (M n : ℕ) :
    ∑ i ∈ Finset.range n \ Finset.Ico M N, sechFeature i u ^ 2 ≤
      M * (2*Real.exp (-p))^2 + Real.exp (-C)^2 := by
  have h : Finset.range n \ Finset.Ico M N ⊆ Finset.range M ∪ Finset.Ico N n := by
    intro i hi
    simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_Ico,Finset.mem_union] at *
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans ?_
  apply le_trans _ (add_le_add (sech_initial hp M) (sech_final hq hC n))
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end KacChapterSeven
