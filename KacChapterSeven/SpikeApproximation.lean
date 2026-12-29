import KacChapterSeven.OutwardSpike

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def errorConstant := 2 * (normalizer * rawTailConstant)

theorem errorConstant_pos : 0 < errorConstant := by
  have hd := sub_pos.mpr decay_range.2
  have hc := normalizer_pos
  unfold errorConstant rawTailConstant
  positivity

theorem outward_approximation {k : ℕ} (hk : 16000 ≤ scale k) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 2 * scale k) ∧
      (∫ x, f x ∂outwardLaw) = 0 ∧
      (∫ x, |x - f x| ∂outwardLaw) ≤ errorConstant / scale k := by
  letI := outward_heavy.1
  let P := outwardLaw
  let T := fun x => trim (scale k) (x + shift)
  let M := ∫ x, T x ∂P
  have hT : Measurable T := (trim_meas _).comp (measurable_id.add_const _)
  have ht (x) : |T x| ≤ scale k := trim_bound (by linarith) _
  have hi : Integrable T P :=
    Integrable.of_bound hT.aestronglyMeasurable _ (ae_of_all _ ht)
  have hm : |M| ≤ scale k := by
    have he := integral_mono hi.norm (integrable_const (μ := P) (scale k)) ht
    exact (norm_integral_le_integral_norm T).trans (by simpa using he)
  let U := fun x => x - (T x - shift)
  have hu : Integrable U P := outward_heavy.2.2.1.sub (hi.sub (integrable_const _))
  have her : (∫ x, |U x| ∂P) ≤ normalizer * rawTailConstant / scale k := trim_error hk
  have heb : |M - shift| ≤ normalizer * rawTailConstant / scale k := by
    have he : (∫ x, U x ∂P) = -(M-shift) := by
      unfold U M P
      rw [integral_sub outward_heavy.2.2.1 (show Integrable (fun x => T x - shift) P from hi.sub (integrable_const _)),outward_heavy.2.2.2.1,
        integral_sub hi (integrable_const _)]
      simp [P]
    rw [← abs_neg,← he]
    exact (norm_integral_le_integral_norm U).trans her
  refine ⟨fun x => T x - M,hT.sub_const _,fun x => ?_,?_,?_⟩
  · linarith only [abs_sub (T x) M,ht x,hm]
  · rw [integral_sub hi (integrable_const _)]
    simp [M,P]
  · have hdom (x : ℝ) : |x - (T x - M)| ≤ |U x| + |M - shift| := by
      rw [show x - (T x - M) = U x + (M-shift) by unfold U; ring]
      exact abs_add_le _ _
    have he := integral_mono
      (outward_heavy.2.2.1.sub (hi.sub (integrable_const M))).abs
      (show Integrable (fun x => |U x| + |M-shift|) P from hu.abs.add (integrable_const _)) hdom
    simp only [Pi.sub_apply] at he
    rw [integral_add hu.abs (integrable_const _),integral_const,probReal_univ,one_smul] at he
    apply le_trans he
    rw [errorConstant,mul_div_assoc]
    linarith only [her,heb]

end KacChapterSeven
