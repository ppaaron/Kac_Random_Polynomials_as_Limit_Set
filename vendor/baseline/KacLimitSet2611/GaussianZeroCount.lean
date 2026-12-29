import KacLimitSet2611.IntervalZeroCount
import KacLimitSet2611.GaussianRegularVersion

/-! Concrete distinct-zero counts of the Gaussian reference process. Joint
measurability includes both real interval endpoints and the coefficient sample.
On one probability-one event all intervals count the original analytic process. -/

open MeasureTheory ProbabilityTheory Set Filter

namespace KacLimitSet2611

noncomputable def gaussianIntervalZeroCount (a b : ℝ) (ω : ℕ → ℝ) : ℕ :=
  {u | u ∈ Icc a b ∧ gaussianRegularProcess u ω = 0}.ncard

theorem measurable_gaussianIntervalZeroCount (a b : ℝ) :
    Measurable (gaussianIntervalZeroCount a b) :=
  measurable_interval_zero_count gaussianRegularProcess gaussianRegularProcess_continuous
    measurable_gaussianRegularProcess gaussianRegularProcess_compact_zeros_finite
    (fun _ => a) (fun _ => b) measurable_const measurable_const

theorem measurable_gaussianIntervalZeroCount_joint :
    Measurable (fun p : (ℝ × ℝ) × (ℕ → ℝ) => gaussianIntervalZeroCount p.1.1 p.1.2 p.2) := by
  exact measurable_interval_zero_count
    (fun u (p : (ℝ × ℝ) × (ℕ → ℝ)) => gaussianRegularProcess u p.2)
    (fun p => gaussianRegularProcess_continuous p.2)
    (fun u => (measurable_gaussianRegularProcess u).comp measurable_snd)
    (fun p => gaussianRegularProcess_compact_zeros_finite p.2)
    (fun p => p.1.1) (fun p => p.1.2)
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)

theorem gaussianIntervalZeroCount_ae_original :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ a b : ℝ,
      gaussianIntervalZeroCount a b ω =
        {u | u ∈ Icc a b ∧ gaussianAnalyticProcess u ω = 0}.ncard := by
  filter_upwards [gaussianRegularProcess_ae_path] with ω hω
  intro a b
  simp only [gaussianIntervalZeroCount,hω]

theorem aemeasurable_originalGaussianZeroCount (a b : ℝ) :
    AEMeasurable (fun ω => {u | u ∈ Icc a b ∧ gaussianAnalyticProcess u ω = 0}.ncard)
      gaussianCoefficientMeasure :=
  (measurable_gaussianIntervalZeroCount a b).aemeasurable.congr
    (gaussianIntervalZeroCount_ae_original.mono (fun _ h => h a b))

theorem gaussianIntervalZeroCount_finite (a b : ℝ) (ω : ℕ → ℝ) :
    {u | u ∈ Icc a b ∧ gaussianRegularProcess u ω = 0}.Finite :=
  gaussianRegularProcess_compact_zeros_finite ω (Icc a b) isCompact_Icc

theorem gaussianIntervalZeroCount_mono {a b c d : ℝ}
    (hca : c ≤ a) (hbd : b ≤ d) (ω : ℕ → ℝ) :
    gaussianIntervalZeroCount a b ω ≤ gaussianIntervalZeroCount c d ω := by
  apply ncard_le_ncard _ (gaussianIntervalZeroCount_finite c d ω)
  exact fun _ h => ⟨⟨hca.trans h.1.1,h.1.2.trans hbd⟩,h.2⟩

theorem gaussianIntervalZeroCount_of_lt {a b : ℝ} (h : b < a) (ω : ℕ → ℝ) :
    gaussianIntervalZeroCount a b ω = 0 := by
  simp [gaussianIntervalZeroCount,Icc_eq_empty_of_lt h]

theorem gaussianIntervalZeroCount_self (a : ℝ) (ω : ℕ → ℝ) :
    gaussianIntervalZeroCount a a ω = if gaussianRegularProcess a ω = 0 then 1 else 0 := by
  classical
  by_cases h : gaussianRegularProcess a ω = 0
  · have he : {u | u ∈ Icc a a ∧ gaussianRegularProcess u ω = 0} = {a} := by
      ext u
      simp only [mem_setOf_eq, mem_Icc, mem_singleton_iff]
      constructor
      · exact fun hu => le_antisymm hu.1.2 hu.1.1
      · intro hu
        subst u
        exact ⟨⟨le_rfl,le_rfl⟩,h⟩
    simp only [gaussianIntervalZeroCount,he,ncard_singleton,if_pos h]
  · have he : {u | u ∈ Icc a a ∧ gaussianRegularProcess u ω = 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have he : u = a := le_antisymm hu.1.2 hu.1.1
      exact h (he ▸ hu.2)
    simp only [gaussianIntervalZeroCount,he,ncard_empty,if_neg h]

noncomputable def gaussianZeroCount (L : ℝ) (ω : ℕ → ℝ) : ℝ :=
  gaussianIntervalZeroCount 0 L ω

theorem measurable_gaussianZeroCount (L : ℝ) : Measurable (gaussianZeroCount L) :=
  Measurable.comp (g := fun n : ℕ => (n : ℝ)) (f := gaussianIntervalZeroCount 0 L)
    (Measurable.of_discrete) (measurable_gaussianIntervalZeroCount 0 L)

theorem measurable_gaussianZeroCount_joint :
    Measurable (fun p : ℝ × (ℕ → ℝ) => gaussianZeroCount p.1 p.2) := by
  have h : Measurable (fun p : ℝ × (ℕ → ℝ) => gaussianIntervalZeroCount 0 p.1 p.2) :=
    Measurable.comp
      (g := fun p : (ℝ × ℝ) × (ℕ → ℝ) => gaussianIntervalZeroCount p.1.1 p.1.2 p.2)
      (f := fun p : ℝ × (ℕ → ℝ) => ((0,p.1),p.2)) measurable_gaussianIntervalZeroCount_joint
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact Measurable.comp (g := fun n : ℕ => (n : ℝ))
    (f := fun p : ℝ × (ℕ → ℝ) => gaussianIntervalZeroCount 0 p.1 p.2) Measurable.of_discrete h

theorem gaussianZeroCount_nonneg (L : ℝ) (ω : ℕ → ℝ) : 0 ≤ gaussianZeroCount L ω :=
  Nat.cast_nonneg _

theorem gaussianZeroCount_mono (ω : ℕ → ℝ) : Monotone (fun L => gaussianZeroCount L ω) := by
  intro a b hab
  change (gaussianIntervalZeroCount 0 a ω : ℝ) ≤ (gaussianIntervalZeroCount 0 b ω : ℝ)
  exact_mod_cast gaussianIntervalZeroCount_mono (le_refl 0) hab ω

theorem gaussianZeroCount_zero (ω : ℕ → ℝ) : gaussianZeroCount 0 ω = 0 := by
  simp [gaussianZeroCount,gaussianIntervalZeroCount_self,gaussianRegularProcess_zero_ne]

theorem gaussianZeroCount_of_nonpos {L : ℝ} (hL : L ≤ 0) (ω : ℕ → ℝ) :
    gaussianZeroCount L ω = 0 :=
  le_antisymm ((gaussianZeroCount_mono ω hL).trans_eq (gaussianZeroCount_zero ω))
    (gaussianZeroCount_nonneg L ω)

theorem gaussianZeroCount_ae_original :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ L : ℝ,
      gaussianZeroCount L ω =
        ({u | u ∈ Icc 0 L ∧ gaussianAnalyticProcess u ω = 0}.ncard : ℝ) := by
  filter_upwards [gaussianIntervalZeroCount_ae_original] with ω hω
  intro L
  exact congrArg (fun n : ℕ => (n : ℝ)) (hω 0 L)

end KacLimitSet2611
