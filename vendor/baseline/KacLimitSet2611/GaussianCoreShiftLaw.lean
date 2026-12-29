import KacLimitSet2611.GaussianStationaryStrongLaw
import KacLimitSet2611.GaussianFiniteCoreScales
import KacLimitSet2611.TwoSignedWindowCounts

/-! Fixed changes to the radius preserve the Gaussian law of large numbers
at the finite-core logarithmic scale. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianSymmetricStripCount (a b : ℝ) (ω : ℕ → ℝ) : ℕ :=
  {t | t∈Icc (-b) (-a) ∪ Icc a b ∧ gaussianRegularProcess t ω=0}.ncard

theorem gaussianSymmetricStripCount_le_centered {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ω : ℕ → ℝ) : gaussianSymmetricStripCount a b ω ≤ gaussianIntervalZeroCount (-b) b ω := by
  refine ncard_le_ncard (fun t h => ⟨?_,h.2⟩) (gaussianIntervalZeroCount_finite _ _ _)
  have hb := ha.trans hab
  rcases h.1 with hn | hp
  · exact ⟨hn.1,hn.2.trans (by linarith only [ha,hb])⟩
  · exact ⟨(by linarith only [ha,hb,hp.1]),hp.2⟩

theorem gaussianCenteredCount_le_strip_add_center {a b c : ℝ} (hbc : b ≤ c)
    (ω : ℕ → ℝ) :
    gaussianIntervalZeroCount (-b) b ω ≤
      gaussianSymmetricStripCount a c ω + gaussianIntervalZeroCount (-a) a ω := by
  let F := fun t => gaussianRegularProcess t ω
  let U := {t | t∈Icc (-c) (-a) ∪ Icc a c ∧ F t=0}
  let V := {t | t∈Icc (-a) a ∧ F t=0}
  have hU : U.Finite := by
    have he : U = {t | t∈Icc (-c) (-a) ∧ F t=0} ∪ {t | t∈Icc a c ∧ F t=0} := by
      ext t
      simp only [U,mem_setOf_eq,mem_union]
      tauto
    rw [he]
    exact (gaussianIntervalZeroCount_finite _ _ _).union (gaussianIntervalZeroCount_finite _ _ _)
  have hsub : {t | t∈Icc (-b) b ∧ F t=0} ⊆ U∪V := by
    intro t ht
    by_cases h : |t|≤a
    · exact Or.inr ⟨abs_le.mp h,ht.2⟩
    · apply Or.inl
      refine ⟨?_,ht.2⟩
      have ht' := (abs_le.mpr ht.1).trans hbc
      rcases le_total 0 t with h₁ | h₁
      · rw [abs_of_nonneg h₁] at h ht'
        exact Or.inr ⟨(lt_of_not_ge h).le,ht'⟩
      · rw [abs_of_nonpos h₁] at h ht'
        exact Or.inl ⟨by linarith only [ht'],by linarith only [lt_of_not_ge h]⟩
  exact (ncard_le_ncard hsub (hU.union (gaussianIntervalZeroCount_finite _ _ _))).trans
    (ncard_union_le U V)

theorem ae_gaussian_centered_core_shift_count_div_log_tendsto (c : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      Tendsto (fun n : ℕ => (gaussianIntervalZeroCount
        (-(gaussianFiniteCoreEndpoint n+c)) (gaussianFiniteCoreEndpoint n+c) ω:ℝ)/
        Real.log (n:ℝ)) atTop (𝓝 (1/Real.pi)) := by
  let L (n : ℕ) := 2*(gaussianFiniteCoreEndpoint n+c)
  have htop : Tendsto L atTop atTop :=
    (tendsto_atTop_add_const_right _ (2*c) tendsto_gaussianFiniteCoreLength_atTop).congr
      (fun n => by unfold L; ring)
  have hshift : Tendsto (fun n : ℕ => (2*c)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop).const_mul (2*c)
  have hratio : Tendsto (fun n : ℕ => L n/Real.log (n:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_gaussianFiniteCoreEndpoint_div_log.const_mul 2).add hshift
    norm_num at h
    exact h.congr (fun n => by unfold L; ring)
  filter_upwards [ae_gaussianCenteredZeroCount_strong_law] with ω hω
  have h := (hω.comp htop).mul hratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [htop.eventually (eventually_gt_atTop 0)] with n hn
  have he : L n/2=gaussianFiniteCoreEndpoint n+c := by unfold L; ring
  change gaussianCenteredZeroCount (L n) ω/L n*(L n/Real.log (n:ℝ))=_
  rw [gaussianCenteredZeroCount,he,div_mul_div_cancel₀ hn.ne']

end KacLimitSet2611
