import KacFiniteMomentLimitSet.LocalIntervalZeroStability
import KacFiniteMomentLimitSet.AnalyticTubeRealC1
import KacFiniteMomentLimitSet.GaussianComplexEuler

set_option autoImplicit false

open Set Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem gaussian_real_analytic_local_difference {sample : ℕ → ℝ} {F P : ℂ → ℂ} {u : ℝ}
    (hPath : ∀ t : ℝ, gaussianComplexSechSeries sample (t : ℂ) = (gaussianRegularProcess t sample : ℂ))
    (hLocal : F =ᶠ[𝓝 (u : ℂ)] (gaussianComplexSechSeries sample + P))
    (hP : AnalyticAt ℂ P (u : ℂ)) :
    (F (u : ℂ)).re - gaussianRegularProcess u sample = (P (u : ℂ)).re ∧
      deriv (fun t : ℝ => (F (t : ℂ)).re) u - deriv (fun t => gaussianRegularProcess t sample) u =
        deriv (fun t : ℝ => (P (t : ℂ)).re) u := by
  have he : (fun t : ℝ => (F (t : ℂ)).re) =ᶠ[𝓝 u]
      (fun t => gaussianRegularProcess t sample + (P (t : ℂ)).re) := by
    filter_upwards [hLocal.comp_tendsto Complex.continuous_ofReal.continuousAt] with t ht
    dsimp only [Function.comp_apply] at ht
    rw [ht, Pi.add_apply, hPath t, Complex.add_re, Complex.ofReal_re]
  have hG := (gaussianRegularProcess_analytic sample u (Set.mem_univ u)).differentiableAt.hasDerivAt
  have hPert := hP.differentiableAt.hasDerivAt.real_of_complex
  have hd := hG.add hPert
  change HasDerivAt (fun t => gaussianRegularProcess t sample + (P (t : ℂ)).re) _ u at hd
  constructor
  · have h := he.eq_of_nhds
    linarith only [h]
  · rw [he.deriv_eq, hd.deriv, hPert.deriv]
    ring

theorem local_Ioc_ncard_eq_of_C1_close {f g : ℝ → ℝ} {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : δ < |f a|) (hb : δ < |f b|)
    (hClose : ∀ t ∈ Icc a b, |f t - g t| < δ ∧ |deriv f t - deriv g t| < δ)
    (hTrans : ∀ t ∈ Icc a b, |f t| ≤ δ → δ ≤ |deriv f t|) :
    {t | t ∈ Ioc a b ∧ f t = 0}.ncard = {t | t ∈ Ioc a b ∧ g t = 0}.ncard := by
  have hfa : f a ≠ 0 := abs_pos.mp (hδ.trans ha)
  have hga : g a ≠ 0 := by
    intro hz
    have h := (hClose a ⟨le_rfl, hab⟩).1
    rw [hz, sub_zero] at h
    exact (not_lt_of_gt ha) h
  have hSets (v : ℝ → ℝ) (hv : v a ≠ 0) :
      {t | t ∈ Ioc a b ∧ v t = 0} = {t | t ∈ Icc a b ∧ v t = 0} := by
    ext t
    constructor
    · rintro ⟨ht, hz⟩
      exact ⟨Ioc_subset_Icc_self ht, hz⟩
    · rintro ⟨ht, hz⟩
      exact ⟨⟨lt_of_le_of_ne ht.1 (fun he => hv (he ▸ hz)), ht.2⟩, hz⟩
  rw [hSets f hfa, hSets g hga]
  exact local_interval_ncard_eq_of_small_value_derivative_perturbation hδ hf hg ha hb
    (fun t ht => (hClose t ht).1) (fun t ht => (hClose t ht).2) hTrans

theorem root_count_le_of_interval_agreement {f g : ℝ → ℝ} {a b c d : ℝ}
    (hI : Icc a b ⊆ Icc c d) (hEq : ∀ t ∈ Icc a b, f t = g t)
    (hg : {t | t ∈ Icc c d ∧ g t = 0}.Finite) :
    {t | t ∈ Icc a b ∧ f t = 0}.Finite ∧
      {t | t ∈ Icc a b ∧ f t = 0}.ncard ≤ {t | t ∈ Icc c d ∧ g t = 0}.ncard := by
  have hSub : {t | t ∈ Icc a b ∧ f t = 0} ⊆ {t | t ∈ Icc c d ∧ g t = 0} := by
    rintro t ⟨ht, hz⟩
    exact ⟨hI ht, (hEq t ht).symm.trans hz⟩
  exact ⟨hg.subset hSub, Set.ncard_le_ncard hSub hg⟩

theorem real_sum_ne_zero_of_dominant {g h e A B : ℝ} (hG : |g| ≤ A) (hE : |e| ≤ B)
    (hLarge : A + B < |h|) : g + h + e ≠ 0 := by
  intro hz
  have he : h = -(g + e) := by linarith only [hz]
  have hAbs : |h| ≤ A + B := by
    rw [he, abs_neg]
    exact (abs_add_le g e).trans (add_le_add hG hE)
  exact (not_lt_of_ge hAbs) hLarge

end KacFiniteMomentLimitSet
