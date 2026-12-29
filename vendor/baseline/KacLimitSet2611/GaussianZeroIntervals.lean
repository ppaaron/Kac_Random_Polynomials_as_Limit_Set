import KacLimitSet2611.GaussianZeroCount

/-! Interval consistency for the actual measurable Gaussian zero counts.
Adjacent closed intervals add when the common endpoint is not a zero. -/

open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem gaussianRegularProcess_ne_zero_ae (u : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, gaussianRegularProcess u ω ≠ 0 := by
  filter_upwards [gaussianRegularProcess_ae_path,gaussianAnalyticProcess_ne_zero_ae u]
    with ω hω hu
  rwa [hω u]

theorem gaussianIntervalZeroCount_self_ae (a : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, gaussianIntervalZeroCount a a ω = 0 := by
  filter_upwards [gaussianRegularProcess_ne_zero_ae a] with ω hω
  simp only [gaussianIntervalZeroCount_self,if_neg hω]

theorem gaussianIntervalZeroCount_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ω : ℕ → ℝ) (hb : gaussianRegularProcess b ω ≠ 0) :
    gaussianIntervalZeroCount a c ω =
      gaussianIntervalZeroCount a b ω + gaussianIntervalZeroCount b c ω := by
  let A := {u | u ∈ Icc a b ∧ gaussianRegularProcess u ω = 0}
  let B := {u | u ∈ Icc b c ∧ gaussianRegularProcess u ω = 0}
  have he : A ∪ B = {u | u ∈ Icc a c ∧ gaussianRegularProcess u ω = 0} := by
    ext u
    constructor
    · rintro (h | h)
      · exact ⟨⟨h.1.1,h.1.2.trans hbc⟩,h.2⟩
      · exact ⟨⟨hab.trans h.1.1,h.1.2⟩,h.2⟩
    · intro h
      by_cases hub : u ≤ b
      · exact Or.inl ⟨⟨h.1.1,hub⟩,h.2⟩
      · exact Or.inr ⟨⟨(lt_of_not_ge hub).le,h.1.2⟩,h.2⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro u hA hB
    have hu : u = b := le_antisymm hA.1.2 hB.1.1
    exact hb (hu ▸ hA.2)
  exact (congrArg Set.ncard he).symm.trans
    (ncard_union_eq hd (gaussianIntervalZeroCount_finite a b ω)
      (gaussianIntervalZeroCount_finite b c ω))

theorem gaussianIntervalZeroCount_add_ae {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, gaussianIntervalZeroCount a c ω =
      gaussianIntervalZeroCount a b ω + gaussianIntervalZeroCount b c ω :=
  (gaussianRegularProcess_ne_zero_ae b).mono (fun ω hω => gaussianIntervalZeroCount_add hab hbc ω hω)

theorem gaussianIntervalZeroCount_eq_halfOpen_ae (a b : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, gaussianIntervalZeroCount a b ω =
      {u | u ∈ Ico a b ∧ gaussianRegularProcess u ω = 0}.ncard := by
  filter_upwards [gaussianRegularProcess_ne_zero_ae b] with ω hω
  apply congrArg Set.ncard
  ext u
  constructor
  · intro h
    have hub : u < b := by
      by_contra h'
      have hu : u = b := le_antisymm h.1.2 (le_of_not_gt h')
      exact hω (hu ▸ h.2)
    exact ⟨⟨h.1.1,hub⟩,h.2⟩
  · exact fun h => ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩

theorem gaussianZeroCount_increment_ae {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, gaussianZeroCount b ω - gaussianZeroCount a ω =
      (gaussianIntervalZeroCount a b ω : ℝ) := by
  filter_upwards [gaussianIntervalZeroCount_add_ae ha hab] with ω hω
  have h : gaussianZeroCount b ω = gaussianZeroCount a ω + (gaussianIntervalZeroCount a b ω : ℝ) := by
    change (gaussianIntervalZeroCount 0 b ω : ℝ) =
      (gaussianIntervalZeroCount 0 a ω : ℝ) + (gaussianIntervalZeroCount a b ω : ℝ)
    exact_mod_cast hω
  linarith

end KacLimitSet2611
