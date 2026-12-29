import KacChapterSeven.OutwardSample

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem selected_moderate : ∀ᵐ u ∂outP, ∀ᶠ k in atTop, ∀ n : ℕ, height k ≤ n →
    u ∈ safeBefore k n → moderate (sampleScale k) u n := by
  letI := outward_heavy.1
  filter_upwards [ae_coefficient_envelope outward_heavy.2.2.1] with u hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  filter_upwards [height_tendsto.eventually (eventually_ge_atTop (N:ℝ)),
    scale_tendsto.eventually (eventually_ge_atTop |shift|),
    scale_tendsto.eventually (eventually_ge_atTop 2)] with k hN' hs hk
  intro n hn hsafe i hi
  have ha := scale_one_le k
  unfold sampleScale
  rcases hi.eq_or_lt with rfl|hl
  · have hn' := hN i (Nat.cast_le.mp (hN'.trans hn)) i (by omega)
    exact hn'.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha))
  · have hb : |u i| ≤ 2*scale k := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp (hsafe i hl)).1,(abs_le.mp (hsafe i hl)).2,
        (abs_le.mp hs).1,(abs_le.mp hs).2]
    have h₁ : 2*scale k ≤ scale k^2 := by nlinarith only [hk]
    exact hb.trans (h₁.trans ((pow_le_pow_right₀ ha (by decide : 2 ≤ 12)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))))

theorem selected_body_count :
    ∀ᵐ u ∂outP, ∀ᶠ k in atTop, ∀ n : ℕ, height k ≤ n → u ∈ safeBefore k n →
      realRootCount (kacPolynomial u n) (Icc 0 (nearCut k)) ≤ sampleCount (sampleScale k)^2 := by
  filter_upwards [sample_success,selected_moderate] with u hu hm
  filter_upwards [hu,hm,sample_degree_lt,scale_tendsto.eventually (eventually_ge_atTop 4)]
    with k hk hmod hd ha
  intro n hn hs
  let A := sampleScale k
  have ha' : 1 < scale k := by linarith
  have hA : 1 < A := one_lt_pow₀ ha' (by decide)
  have hp := zero_lt_one.trans hA
  have hu' := hmod n hn hs
  have hb : nearCut k ≤ 1-10/A := by
    unfold nearCut
    apply sub_le_sub_left
    have hx : 10 ≤ scale k ^ 2 := by nlinarith only [ha]
    rw [div_le_div_iff₀ hp (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (by
      unfold A sampleScale; rw [← pow_add])
  have hpre (i : ℕ) (hi : i < sampleCount A) : 2/A < |kacEval u (sampleDegree k) (samplePoint i)| :=
    lt_of_not_ge fun he => hk (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,he⟩)
  have hJ : 0 < sampleCount A := Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos hA))
  have h0 := hpre 0 hJ
  rw [samplePoint,pow_zero,sub_self,kacEval_zero] at h0
  have hu0 : u 0 ≠ 0 := abs_pos.mp (lt_trans (by positivity) h0)
  refine sample_cover hA hu' hu0 hb ?_
  intro i hi hbi
  have hle : samplePoint i ≤ slowRadius A := by
    unfold slowRadius
    exact hbi.trans (hb.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hp.le) _))
  have ht := disk_tail hA hu' ⟨sample_point_nn i,hle⟩ (Nat.le_ceil _) (Nat.cast_le.mp (hd.trans hn))
  have hdiff := abs_sub_abs_le_abs_sub (kacEval u (sampleDegree k) (samplePoint i))
    (kacEval u n (samplePoint i))
  rw [abs_sub_comm (kacEval u (sampleDegree k) (samplePoint i)) (kacEval u n (samplePoint i))] at hdiff
  change 1/A < _
  change |kacEval u n (samplePoint i) - kacEval u (sampleDegree k) (samplePoint i)| ≤ 1/A at ht
  linarith only [ht,hdiff,hpre i hi,show 2/A=1/A+1/A by ring]

end KacChapterSeven
