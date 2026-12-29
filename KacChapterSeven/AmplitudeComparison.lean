import KacChapterSeven.BalanceStep

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem prefix_after {m : Path} (hm : ∀ i, 2 ≤ m i) {b : Path} {i : ℕ}
    (hi : prefixSD m b i * √(m i) ≤ |b i|) :
    prefixSD m b (i+1) * √(m i) ≤ |b i| * 2 := by
  have hpos : 0 < m i := by linarith [hm i]
  have hv := (le_div_iff₀ hpos).mp (show V m b i ≤ 3*b i^2/m i by
    rw [mul_div_assoc]; exact (V_bounds hm b i).2)
  have h := pow_le_pow_left₀ (mul_nonneg (prefixSD_pos hm _ _).le (Real.sqrt_nonneg _)) hi 2
  rw [mul_pow,Real.sq_sqrt hpos.le,sq_abs,prefix_variance hm] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hpos.le,mul_pow,sq_abs,prefix_variance hm,Finset.sum_range_succ]
  linarith only [h,hv]

theorem amplitude_comparison {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) :
    prefixSD m b i * √(m i) ≤ |b i| ∧
    |b i| ≤ prefixSD m b i * √(m i) * Real.exp L := by
  have hm := all_scales hp (by linarith)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let k := clusterIndex i
    obtain ⟨hl,hu⟩ := cluster_bounds i
    change firstLayer k ≤ i at hl
    change i < firstLayer (k+1) at hu
    rcases hl.eq_or_lt with he | hl'
    · have h := (hp.2 k).2.2.1 0 (Nat.succ_pos _)
      rw [Nat.add_zero,he,pow_zero,one_mul] at h
      have he' : |b i| = prefixSD m b i * √(m i) * Real.exp L := by
        conv_lhs => rw [h,abs_of_nonneg
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (prefixSD_pos hm _ _).le) (Real.sqrt_nonneg _))]
        ring
      rw [he']
      exact ⟨le_mul_of_one_le_right (mul_nonneg (prefixSD_pos hm _ _).le (Real.sqrt_nonneg _))
        (Real.one_le_exp (by linarith)),le_rfl⟩
    · obtain _ | j := i
      · omega
      rw [firstLayer] at hu
      have hl'' : firstLayer k ≤ j := by omega
      have hu' : j < firstLayer k+(k+1) := by omega
      obtain ⟨h₁,h₂⟩ := within_factor hp hL hl'' hu'
      have ha := prefix_after hm (ih j (by omega)).1
      have hs : √(m (j+1)) ≤ √(m j) * 20 := by
        have hj : 0 < m j := by linarith [hm j]
        rw [consecutive_scale hp hl'' hu',Real.sqrt_mul hj.le]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [q_le]⟩
      constructor
      · apply (mul_le_mul_of_nonneg_left hs (prefixSD_pos hm _ _).le).trans
        linarith only [ha,h₁]
      · apply h₂.trans
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (prefix_amplitude hm b (Nat.lt_succ_self j)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (sixty_mono hp hL (Nat.le_succ j))) (prefixSD_pos hm _ _).le)

theorem amplitude_after {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) :
    |b i| ≤ prefixSD m b (i+1) * √(m i) ∧
    prefixSD m b (i+1) * √(m i) ≤ |b i| * 2 :=
  ⟨prefix_amplitude (all_scales hp (by linarith)) _ (Nat.lt_succ_self i),
    prefix_after (all_scales hp (by linarith)) (amplitude_comparison hp hL i).1⟩

end KacChapterSeven
