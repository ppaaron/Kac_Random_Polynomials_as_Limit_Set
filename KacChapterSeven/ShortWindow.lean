import KacChapterSeven.ProfileTypical
import KacLimitSet2611.KacForwardStripComparison
import KacSecondMomentLimitSet.SignedCoreTailTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def shortClose (n : ℕ) (b : ℝ) (x g : Path) :=
  ∀ σ : ℝ, |σ| = 1 → ∀ t ∈ Icc (shortStart n) b,
    JetClose (kacSechEval (signedKacCoefficients σ g) n)
      (kacSechEval (signedKacCoefficients σ x) n) t (shortError n/2)

def shortGuard (n : ℕ) (ε : ℝ) (g : Path) :=
  ∀ b ∈ Icc (shortStart n) (gaussianFiniteCoreEndpoint n),
    ∀ x : Path, (∃ i ≤ n, x i ≠ 0) → shortClose n b x g →
      gaussianCenteredZeroCount (2*b) g ≤
        signedPolynomialWindowCount x n (shortStart n) b + 3*ε*Real.log n

theorem short_guard_typical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Path) (hG : ∀ n, MeasurePreserving (G n) μ gaussianCoefficientMeasure)
    (hi : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => gaussianCenteredZeroCount (2*shortStart n) (G n ω) /
      Real.log n) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Typical μ (fun n ω => shortGuard n ε (G n ω)) := by
  have h₁ (σ : ℝ) (hσ : |σ| = 1) : Typical μ (fun n ω =>
      profileGuard n ε (signedKacCoefficients σ (G n ω)) ∧
      ∀ t, gaussianRegularProcess t (signedKacCoefficients σ (G n ω)) =
        gaussianRegularProcess (σ*t) (G n ω)) := by
    apply (profile_typical _ (fun n =>
      (signedKacCoefficients_measurePreserving hσ).comp (hG n)) he).combine
    exact Typical.of_ae (ae_all_iff.mpr fun n => (hG n).quasiMeasurePreserving.ae
      (ae_gaussianRegularProcess_signed hσ))
  have h₂ : Typical μ (fun n ω => gaussianCenteredZeroCount (2*shortStart n) (G n ω) ≤
      ε*Real.log n) := by
    apply Typical.of_meas (fun n => measurableSet_le
      ((measurable_gaussianCenteredZeroCount _).comp (hG n).measurable) measurable_const)
    filter_upwards [hi] with ω hω
    filter_upwards [hω.eventually (ge_mem_nhds he),eventually_gt_atTop 1] with n hn hn'
    exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast hn'))).mp hn
  apply ((h₁ 1 (by norm_num)).combine ((h₁ (-1) (by norm_num)).combine h₂)).push
  filter_upwards [(tendsto_kacMainWindowStart_atTop
    (show (0:ℝ) < 0.95 by norm_num)).eventually (eventually_gt_atTop 0)] with n hn ω hw
  intro b hb x hx hc
  obtain ⟨⟨hp,hp'⟩,⟨hm,hm'⟩,hl⟩ := hw
  obtain ⟨i,hi,hix⟩ := hx
  have hu := hp b hb _ (kacPolynomial_signed_ne_zero hi hix (by norm_num : (1:ℝ) ≠ 0))
    (hc 1 (by norm_num))
  have hv := hm b hb _ (kacPolynomial_signed_ne_zero hi hix (by norm_num : (-1:ℝ) ≠ 0))
    (hc (-1) (by norm_num))
  have hh := gaussian_signed_counts (a:=shortStart n) (b:=b) (g:=G n ω) hn (by
    intro σ hσ
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
    · exact hp'
    · exact hm')
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hh'
  unfold gaussianCenteredZeroCount at hl ⊢
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hl ⊢
  unfold signedPolynomialWindowCount
  linarith only [hl,hu,hv,hh']

end KacChapterSeven
