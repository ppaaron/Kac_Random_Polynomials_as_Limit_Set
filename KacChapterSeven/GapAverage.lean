import KacChapterSeven.BandAverage

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem scaled_band_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {d D C B : ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hB : 0 < B) (hb : ∀ k w, X k w ∈ Icc (0:ℝ) (B*width k))
    (hD : 0 < D) (hC : 0 ≤ C) (hd : d < D/2)
    (he : ∀ᶠ k in atTop, D*width k-C ≤ ∫ w, X k w ∂P) :
    ∀ᵐ w ∂P, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, d * (n:ℝ)^2 ≤ ∑ k ∈ Finset.Ico K n, X k w := by
  apply ae_all_iff.mpr
  intro K
  let F (k : ℕ) (x : ℝ) := if K ≤ k then x/B else 0
  let Y (k : ℕ) := F k ∘ X k
  have hf (k : ℕ) : Measurable (F k) := by
    unfold F
    split_ifs <;> fun_prop
  have hy (k : ℕ) (w : Ω) : Y k w ∈ Icc (0:ℝ) (width k) := by
    simp only [Y,Function.comp_apply,F]
    split_ifs
    · rw [Set.mem_Icc,div_le_iff₀ hB,mul_comm]
      exact ⟨div_nonneg (hb k w).1 hB.le,(hb k w).2⟩
    · exact ⟨le_rfl,(width_pos k).le⟩
  have hu : d/B < D/B/2 := by rw [div_right_comm]; exact div_lt_div_of_pos_right hd hB
  have hv : ∀ᶠ k in atTop, D/B*width k-C/B ≤ ∫ w, Y k w ∂P := by
    filter_upwards [he,eventually_ge_atTop K] with k hk hK
    simp only [Y,F,Function.comp_apply,if_pos hK,integral_div]
    rw [div_mul_eq_mul_div,← sub_div]
    exact div_le_div_of_nonneg_right hk hB.le
  have ht := weighted_band_ae (X := Y) (fun k => (hf k).comp (hm k))
    (hi.comp F hf) hy (div_pos hD hB) (div_nonneg hC hB.le) hu hv
  filter_upwards [ht] with w hw
  filter_upwards [hw] with n hn
  have heq : (∑ k ∈ Finset.range n, Y k w) = (∑ k ∈ Finset.Ico K n, X k w)/B := by
    simp only [Y,F,Function.comp_apply,← Finset.sum_filter]
    rw [show (Finset.range n).filter (fun k => K ≤ k) = Finset.Ico K n by
      ext i; simp [and_comm], Finset.sum_div]
  rw [heq,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hB] at hn
  exact hn

theorem gap_average {m b : Path} {L γ c d : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) (hc : 0 < c) (hc' : c < 1/π)
    (hd : d < 2*(L-γ)*c) :
    ∃ h > (0:ℝ), ∃ a > (0:ℝ), ∀ᵐ w ∂tableLaw m, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      d * (n:ℝ)^2 ≤ ∑ k ∈ Finset.Ico K n, gapTally L γ h a m b k w := by
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  obtain ⟨h,hh,a,ha,he⟩ := gapTally_mean hp hL hγ hg hc hc'
  have := sub_pos.mpr hg
  exact ⟨h,hh,a,ha,scaled_band_ae (gapTally_meas hm _ _ _ _ _)
    (gapTally_indep hm hL hγ _ _ _) (by positivity) (gapTally_bounds hg hh _ _ _)
    (by positivity) (by positivity) (by linarith only [hd]) he⟩

end KacChapterSeven
