import KacChapterSeven.RatioIntegral

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem ratio_nonneg (D : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    0 ≤ ratioTerm D z y := by unfold ratioTerm; positivity

theorem ratio_le_one (D : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : z < y) :
    ratioTerm D z y ≤ 1 :=
  pow_le_one₀ (div_nonneg hz (hz.trans hy.le)) ((div_le_one (hz.trans_lt hy)).mpr hy.le)

theorem ratio_cap {D : ℕ} (hD : 0 < D) {z L : ℝ} (hz : 0 < z) (hl : 0 ≤ L)
    (f : ℝ → ℝ) (hf : ∀ y > 0, f y = 0 ∨
      (z < y ∧ 1-L ≤ ratioTerm D z y ∧ f y = ratioTerm D z y)) :
    (∫ y, f y ∂markExp) ≤ Real.exp (-z) * (z/D*L) := by
  obtain ⟨A,hm,hs,hr,hv⟩ := ratio_region hD hz hl
  have ha : A ⊆ Ioi 0 := hs.trans (Ioi_subset_Ioi hz.le)
  have hu : IntegrableOn (fun y => Real.exp (-z) * ratioTerm D z y) A :=
    ((ratio_integral hD hz z).1.mono_set hs).const_mul _
  rw [markExp_integral]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
  rw [←integral_const_mul,←inter_eq_self_of_subset_right ha,←setIntegral_indicator hm]
  apply integral_mono_of_nonneg _ (hu.integrable_indicator hm).integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change Real.exp (-y)*f y ≤ _
    rcases hf y hy with he|⟨hz',hh,he⟩
    · rw [he,mul_zero]
      exact Set.indicator_nonneg (fun t ht =>
        mul_nonneg (Real.exp_pos _).le (ratio_nonneg D hz.le (le_of_lt (ha ht)))) _
    · rw [Set.indicator_of_mem (hr _ hz' hh),he]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hz'.le))
        (ratio_nonneg D hz.le (le_of_lt hy))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 ≤ Real.exp (-y) * f y
    apply mul_nonneg (Real.exp_pos _).le
    rcases hf y hy with he|⟨_,_,he⟩
    · exact he.ge
    · exact (ratio_nonneg D hz.le (le_of_lt hy)).trans_eq he.symm

end KacChapterSeven
