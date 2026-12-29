import KacChapterSeven.ClusterGrowth

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem sum_blocks (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (firstLayer n), f i) = ∑ k ∈ Finset.range n, ∑ i ∈ block k, f i := by
  induction n with
  | zero => simp [firstLayer]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, block,
      Finset.sum_range_add_sum_Ico _ (first_strict (Nat.lt_succ_self n)).le]

theorem summable_by_blocks {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hs : Summable g) (h : ∀ k, (∑ i ∈ block k, f i) ≤ g k) : Summable f := by
  apply summable_of_sum_le (c := ∑' k, g k) hf
  intro u
  let n := u.sup id + 1
  have hu : u ⊆ Finset.range (firstLayer n) := by
    intro i hi
    exact Finset.mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le
      (first_strict.id_le n))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => hf i)).trans ?_
  rw [sum_blocks]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (hs.sum_le_tsum _ (fun i _ => hg i))

variable {m b : ℕ → ℝ} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
include hp hL

theorem expansion_summable :
    Summable (fun k => expansion L k * radius m b k) := by
  have hl : 0 ≤ L := by linarith
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 4] with k hk
  have hw : 5 ≤ width k := by unfold width; exact_mod_cast Nat.succ_le_succ hk
  have he : expansion L (k+1) * Real.exp ((9-L)*width k) ≤ (1/2:ℝ) * expansion L k := by
    have hc : (L+9)*width (k+1) + (9-L)*width k ≤ -1 + (L+9)*width k := by
      rw [show width (k+1) = width k + 1 by simp [width]]
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hw)]
    rw [expansion, expansion, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr hc).trans ?_
    rw [Real.exp_add,Real.exp_neg]
    exact mul_le_mul_of_nonneg_right (by rw [← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.exp_one_gt_d9])
      (Real.exp_pos _).le
  have hpos (i : ℕ) : 0 ≤ expansion L i := (Real.exp_pos _).le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hpos _) (radius_nn _ _ _)),
    abs_of_nonneg (mul_nonneg (hpos _) (radius_nn _ _ _))]
  refine (mul_le_mul_of_nonneg_left (radius_step hp hl k) (hpos _)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (radius_nn _ _ _)

theorem cluster_norm_bound (k : ℕ) :
    (∑ i ∈ block k, ∫ x, ‖Z b i x‖ ∂marks m) ≤ expansion L k * radius m b k := by
  have hl : 0 ≤ L := by linarith
  have hm := all_scales hp hl
  have hr : 0 < m (firstLayer k) := lt_of_lt_of_le (by norm_num) (hm _)
  have hterm (i) (hi : i ∈ block k) :
      (∫ x, ‖Z b i x‖ ∂marks m) ≤ 3/2 * (boundFactor L k * radius m b k) := by
    rw [Z_abs hm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (div_le_div₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sd_nn _ _ _))
      (Real.sqrt_nonneg _)) (block_amplitude hp hl k i hi) hr (block_min hp hl k i hi)).trans_eq ?_
    rw [radius,boundFactor]
    have hsq := Real.sq_sqrt hr.le
    field_simp
    ring_nf
    rw [hsq]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, block_size, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (radius_nn _ _ _)
  have hb : (width k + 1) * (3/2) ≤ Real.exp (3*width k) := by
    linarith [Real.add_one_le_exp (3*width k),width_ge k]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [expansion, ← Real.exp_add, Real.exp_le_exp]
  linarith

theorem marks_norm_summable :
    Summable (fun i => ∫ x, ‖Z b i x‖ ∂marks m) :=
  summable_by_blocks (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (Real.exp_pos _).le (radius_nn _ _ _))
    (expansion_summable hp hL) (cluster_norm_bound hp hL)

end KacChapterSeven
