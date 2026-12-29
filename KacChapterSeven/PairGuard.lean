import KacChapterSeven.ShortTypical

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

abbrev BiPath := ℤ → ℝ

def bothGuard (ε : ℝ) (n : ℕ) (g : BiPath) :=
  (shortGuard n ε (gaussianForwardCoefficients g) ∧
   signedRootPrefix n (gaussianForwardCoefficients g)) ∧
  (shortGuard n ε (gaussianBackwardCoefficients n g) ∧
   signedRootPrefix n (gaussianBackwardCoefficients n g))

theorem backward_preserving (n : ℕ) :
    MeasurePreserving (gaussianBackwardCoefficients n) gaussianBilateralMeasure
      gaussianCoefficientMeasure :=
  ⟨measurable_gaussianBackwardCoefficients _,gaussianBackwardCoefficients_map _⟩

theorem both_typical {ε : ℝ} (he : 0 < ε) :
    Typical gaussianBilateralMeasure (bothGuard ε) := by
  let F (_ : ℕ) := gaussianForwardCoefficients
  let G (n : ℕ) := gaussianBackwardCoefficients (n:ℤ)
  have hf (n : ℕ) : MeasurePreserving (F n) gaussianBilateralMeasure gaussianCoefficientMeasure :=
    gaussianForwardCoefficients_preserving
  have hh := gaussianForwardCoefficients_preserving.quasiMeasurePreserving.ae short_forward_inner
  exact ((short_guard_typical F hf hh he).combine (prefix_typical F hf)).combine
    ((short_guard_typical G backward_preserving short_reverse_inner he).combine
      (prefix_typical G backward_preserving))

def shortLength (q : ℝ) (K : ℕ) := gaussianBlockWindow (powerCount q K)
def shortEnd (q : ℝ) (K : ℕ) := shortLength q K / 2

theorem shortLength_growth {q : ℝ} (hq : 0 < q) : Tendsto (shortLength q) atTop atTop :=
  tendsto_gaussianBlockWindow_atTop.comp (powerCount_growth hq)

theorem shortLength_limit {q : ℝ} (hq : 0 < q) :
    Tendsto (fun K : ℕ => shortLength q K / Real.log K) atTop (𝓝 q) := by
  have h₁ : Tendsto (fun K : ℕ => Real.log (powerCount q K)/Real.log K) atTop (𝓝 q) := by
    have hl := (tendsto_const_nhds (x:=q)).sub
      (tendsto_log_natCast_atTop.const_div_atTop (Real.log 2))
    rw [sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (tendsto_const_nhds (x:=q))
    · filter_upwards [powerCount_lo hq,eventually_gt_atTop 1] with K hk ht
      have hp : 0 < (K:ℝ) := by positivity
      have hh := Real.log_le_log (by positivity) hk
      rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow hp] at hh
      have hv : 0 < Real.log K := Real.log_pos (by exact_mod_cast ht)
      rw [le_div_iff₀ hv,sub_mul,div_mul_cancel₀ _ hv.ne']
      exact hh
    · filter_upwards [eventually_gt_atTop 1,(powerCount_growth hq).eventually
        (eventually_gt_atTop 0)] with K hk ht
      rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast hk))]
      have h := Real.log_le_log (by positivity) (powerCount_le q K)
      rwa [Real.log_rpow (by positivity)] at h
  have hu := (tendsto_gaussianBlockWindow_div_log.comp (powerCount_growth hq)).mul h₁
  rw [one_mul] at hu
  apply hu.congr'
  filter_upwards [(powerCount_growth hq).eventually (eventually_gt_atTop 1)] with K hk
  dsimp only [Function.comp_apply,shortLength]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hk)).ne']

end KacChapterSeven
