import KacChapterSeven.OutwardDyadic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem crossing_summable :
    Summable (fun k => outP.real (⋃ s, dyadicCrossing k s)) := by
  letI := outP_probability
  let C := 8 / slope^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hsum := ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left C).mul_right (1-(1:ℝ)/2)⁻¹
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k => ?_) hsum
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (C*(1/4)^k)
  rw [← ht.tsum_eq]
  have hp (s : ℕ) : 0 ≤ C*(1/4)^k*(1/2)^s := by positivity
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hp)
  rw [ENNReal.ofReal_tsum_of_nonneg hp ht.summable]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun s => ?_))
  exact (ofReal_measureReal (measure_ne_top outP (dyadicCrossing k s))).ge.trans
    (ENNReal.ofReal_le_ofReal (crossing_budget k s))

theorem offset_small :
    ∀ᵐ x ∂outP, ∀ᶠ k in atTop, ∀ j : ℕ, startLength k ≤ j →
      (∑ i ∈ Finset.range j, truncOffset k (x i)) ≤ j * slope / scale k := by
  letI := outP_probability
  filter_upwards [ae_eventually_notMem_of_summable_measureReal crossing_summable] with x hx
  filter_upwards [hx] with k hk
  intro j hj
  have hn := startLength_pos k
  obtain ⟨s,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hn).mpr (Nat.cast_le.mpr hj))
    (by norm_num : (1:ℝ) < 2)
  let N := 2 ^ s * startLength k
  have h₃ : N ≤ j := by
    unfold N
    exact_mod_cast (le_div_iff₀ hn).mp h₁
  have h₄ : j ≤ 2*N := by
    unfold N
    rw [pow_succ'] at h₂
    have hh := (div_lt_iff₀ hn).mp h₂
    rw [mul_assoc] at hh
    exact_mod_cast hh.le
  have ha := zero_lt_one.trans_le (scale_one_le k)
  have hc := slope_pos
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₃) hc.le) ha.le)
  by_contra! h
  apply hk
  refine mem_iUnion.mpr ⟨s,j,h₄,?_⟩
  simp only [one_pow,one_mul]
  exact h.le.trans (le_abs_self _)

theorem negative_sum :
    ∀ᵐ x ∂outP, ∀ᶠ k in atTop, ∀ n : ℕ, x ∈ safeBefore k n →
      ∀ j : ℕ, startLength k ≤ j → j ≤ n →
        (∑ i ∈ Finset.range j, x i) ≤ -(j * slope / scale k) := by
  filter_upwards [offset_small] with x hx
  filter_upwards [hx,outward_drift] with k hk hd
  intro n hn j hj hj'
  have he : (∑ i ∈ Finset.range j, x i) =
      (∑ i ∈ Finset.range j, truncOffset k (x i)) + j * (truncMean k - shift) := by
    rw [← nsmul_eq_mul,← Finset.card_range j,← Finset.sum_const,Finset.card_range,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold truncOffset trim
    rw [if_pos (hn i ((Finset.mem_range.mp hi).trans_le hj'))]
    ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg j)
  have hu := hk j hj
  unfold slope at *
  simp only [div_eq_mul_inv] at hm hu ⊢
  linarith only [hm,hu]

end KacChapterSeven
