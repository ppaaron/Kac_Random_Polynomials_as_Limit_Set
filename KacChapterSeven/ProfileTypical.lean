import KacChapterSeven.ProfileGuard
import KacLimitSet2611.TwoSignedWindowCounts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem profile_typical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Path) (hG : ∀ n, MeasurePreserving (G n) μ gaussianCoefficientMeasure)
    {ε : ℝ} (he : 0 < ε) : Typical μ (fun n ω => profileGuard n ε (G n ω)) := by
  obtain ⟨B,hB,h⟩ := row_safe_typical G hG (by norm_num : (0.95:ℝ) < 1)
    (by norm_num : (3:ℝ)/4 < 0.8)
  have hrow : Typical μ (fun n ω => G n ω ∈ rowSafe B 0.95 0.8 ε n) :=
    Typical.of_meas (fun n => (hG n).measurable (rowSafe_meas _ _ _ _ n)) (h ε he)
  apply (hrow.combine (series_typical G hG)).push
  filter_upwards [poly_jet_small,eventually_kacSechCore_value_deriv_truncation_le 1 0,
    row_lower (κ:=0.8) hB (by norm_num : (0.95:ℝ) < 1)] with n hn htr hl ω hg
  intro b hb u hu hc
  have hf := kacSechEval_interval_zeroSet_finite hu (shortStart n) b
  have hh := hl _ ε hg.1 b hb _ (differentiable_kacSechEval u n).continuous hf
  rw [←ncard_kacSechEval_interval_eq_realRootCount hu]
  apply hh
  intro t ht
  have ht' : 0 ≤ t := (Real.rpow_nonneg (Real.log_natCast_nonneg n) 0.95).trans ht.1
  have hu' : |t| ≤ gaussianFiniteCoreEndpoint n+0 := by
    rw [abs_of_nonneg ht',add_zero]
    exact ht.2.trans hb.2
  have hd := htr _ hg.2.1 t hu'
  simp only [pow_one] at hd
  have hsub : JetClose (kacSechPowerSeries (G n ω)) (kacSechEval (G n ω) n) t
      ((n:ℝ)+1)⁻¹ := hd
  rw [hg.2.2]
  exact (hsub.trans (hc t ht)).mono (show _ ≤ shortError n by linarith only [hn])

theorem gaussian_signed_counts {g : Path} {a b : ℝ} (ha : 0 < a)
    (h : ∀ σ : ℝ, |σ| = 1 → ∀ t,
      gaussianRegularProcess t (signedKacCoefficients σ g) = gaussianRegularProcess (σ*t) g) :
    gaussianIntervalZeroCount (-b) b g ≤
      gaussianIntervalZeroCount a b (signedKacCoefficients 1 g) +
      gaussianIntervalZeroCount a b (signedKacCoefficients (-1) g) +
      gaussianIntervalZeroCount (-a) a g := by
  let S := {t | t ∈ Icc (-b) (-a) ∪ Icc a b ∧ gaussianRegularProcess t g = 0}
  let A := {t | t ∈ Icc (-a) a ∧ gaussianRegularProcess t g = 0}
  have hu : {t | t ∈ Icc (-b) b ∧ gaussianRegularProcess t g = 0} ⊆ S ∪ A := by
    rintro t ⟨⟨hl,hr⟩,ht⟩
    by_cases h₁ : t ≤ -a
    · exact Or.inl ⟨Or.inl ⟨hl,h₁⟩,ht⟩
    by_cases h₂ : a ≤ t
    · exact Or.inl ⟨Or.inr ⟨h₂,hr⟩,ht⟩
    exact Or.inr ⟨⟨le_of_not_ge h₁,le_of_not_ge h₂⟩,ht⟩
  have hs : S.Finite := (gaussianIntervalZeroCount_finite (-b) b g).subset (by
    rintro t ⟨ht,hz⟩
    refine ⟨?_,hz⟩
    rcases ht with h|h <;> constructor <;> linarith only [h.1,h.2,ha])
  apply ((ncard_le_ncard hu (hs.union (gaussianIntervalZeroCount_finite _ _ _))).trans
    (ncard_union_le _ _)).trans
  apply Nat.add_le_add_right
  have h₁ (t : ℝ) : gaussianRegularProcess t (signedKacCoefficients 1 g) =
      gaussianRegularProcess t g := by simpa using h 1 (by norm_num) t
  have h₂ (t : ℝ) : gaussianRegularProcess t (signedKacCoefficients (-1) g) =
      gaussianRegularProcess (-t) g := by simpa using h (-1) (by norm_num) t
  have hneg := gaussianIntervalZeroCount_finite a b (signedKacCoefficients (-1) g)
  simp_rw [h₂] at hneg
  unfold gaussianIntervalZeroCount
  simp_rw [h₁,h₂]
  exact (ncard_zeroSet_two_signed_intervals ha (gaussianIntervalZeroCount_finite a b g) hneg).le

end KacChapterSeven
