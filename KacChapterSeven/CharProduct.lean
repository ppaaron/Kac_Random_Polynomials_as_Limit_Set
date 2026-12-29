import KacChapterSeven.CharTaylor

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def third (ν : Measure ℝ) := ∫ x, |x| ^ 3 ∂ν

theorem third_nonneg (ν : Measure ℝ) : 0 ≤ third ν :=
  integral_nonneg (fun _ => by positivity)

theorem gaussian_third : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
  simpa using integrable_abs_rpow_standardGaussian_of_le_three
    (p := (↑(3:ℕ):ℝ)) (by norm_num) (by norm_num)

theorem charFun_gaussian_gap {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : (∫ x, x ∂ν) = 0) (hs : (∫ x, x ^ 2 ∂ν) = 1)
    (hi : Integrable (fun x => |x|^3) ν) (t : ℝ) :
    ‖charFun ν t - charFun (gaussianReal 0 1) t‖ ≤
      4*(third ν + third (gaussianReal 0 1))*|t|^3 := by
  have h₁ := int_charTaylor (P := ν) measurable_id
    (memLp_two_of_second_moment_one measurable_id hs) hm hs hi t
  have h₂ := int_charTaylor (P := gaussianReal 0 1) measurable_id
    (memLp_two_of_second_moment_one measurable_id integral_standardGaussian_sq)
    integral_id_gaussianReal integral_standardGaussian_sq gaussian_third t
  rw [Measure.map_id] at h₁ h₂
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 - (t:ℂ)^2/2) _).trans
    ((add_le_add h₁ h₂).trans_eq (by unfold third; simp only [id_eq]; ring))

theorem charFun_gaussian_one (t : ℝ) : ‖charFun (gaussianReal 0 1) t - 1‖ ≤ t^2 := by
  rw [charFun_gaussianReal,show (t:ℂ)*↑(0:ℝ)*Complex.I - ↑(↑(1:NNReal):ℝ)*(t:ℂ)^2/2 =
    Complex.ofReal (-(t^2/2)) by simp,← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  linarith [Real.one_sub_le_exp_neg (t^2/2),sq_nonneg t]

theorem prod_char_diff (S : Finset ℕ) {f g : ℕ → ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ ∑ i ∈ S, ‖f i - g i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g i * ∏ j ∈ S, f j) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hf j)))
      ((mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih)

theorem char_product_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : (∫ x, x ∂ν) = 0) (hs : (∫ x, x ^ 2 ∂ν) = 1)
    (hi : Integrable (fun x => |x|^3) ν) {S T : Finset ℕ} (hST : S ⊆ T) (a : ℕ → ℝ) :
    ‖(∏ i ∈ S, charFun ν (a i)) - ∏ i ∈ T, charFun (gaussianReal 0 1) (a i)‖ ≤
      4*(third ν + third (gaussianReal 0 1))*(∑ i ∈ S, |a i|^3) +
      ∑ i ∈ T \ S, a i ^ 2 := by
  let g (i : ℕ) := charFun (gaussianReal 0 1) (a i)
  have hg (i : ℕ) : ‖g i‖ ≤ 1 := norm_charFun_le_one _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∏ i ∈ S, g i) _).trans
    (add_le_add ((prod_char_diff S (fun i => norm_charFun_le_one _) hg).trans ?_) ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => charFun_gaussian_gap hm hs hi _
  · have hu := prod_char_diff (T \ S) hg (g := fun _ => 1) (by simp)
    simp only [Finset.prod_const_one] at hu
    change ‖(∏ i ∈ S, g i) - ∏ i ∈ T, g i‖ ≤ _
    rw [← Finset.prod_sdiff hST, norm_sub_rev, ← sub_one_mul, norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hg j)))
    exact hu.trans (Finset.sum_le_sum fun _ _ => charFun_gaussian_one _)

end KacChapterSeven
