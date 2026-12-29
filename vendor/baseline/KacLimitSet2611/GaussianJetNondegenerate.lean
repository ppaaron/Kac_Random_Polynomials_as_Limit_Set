import KacLimitSet2611.GaussianJetProjection
import KacLimitSet2611.PolynomialJetSeparation

/-! Every nonzero linear combination of the value and first-derivative vectors
at distinct times has positive variance, with no restriction on their number. -/

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace KacLimitSet2611

theorem sech_jet_weights_eq_zero {ι : Type*} [Fintype ι] (u c d : ι → ℝ)
    (hu : Function.Injective u)
    (h : ∀ n, ∑ i, (c i * sechFeature n (u i) + d i * sechFeatureDeriv n (u i)) = 0) :
    (∀ i, c i = 0) ∧ (∀ i, d i = 0) := by
  let x := fun i => Real.tanh (u i)
  let s := fun i => (Real.cosh (u i))⁻¹
  let a := fun i => (c i - d i * x i) * s i
  let b := fun i => d i * s i ^ 3
  have hz := polynomial_jet_weights_eq_zero x a b (Real.tanh_injective.comp hu) (by
    intro n
    calc
      _ = ∑ i, (c i * sechFeature n (u i) + d i * sechFeatureDeriv n (u i)) := by
        apply sum_congr rfl
        intro i _
        simp only [a, b, x, s, sechFeature, sechFeatureDeriv]
        ring
      _ = 0 := h n)
  have hs (i : ι) : s i ≠ 0 := (inv_pos.mpr (Real.cosh_pos (u i))).ne'
  have hd (i : ι) : d i = 0 :=
    (mul_eq_zero.mp (hz.2 i)).resolve_right (pow_ne_zero _ (hs i))
  refine ⟨fun i => (mul_eq_zero.mp ?_).resolve_right (hs i), hd⟩
  simpa only [a, hd i, zero_mul, sub_zero] using hz.1 i

theorem gaussianRegularJet_variance_pos {ι : Type*} [Fintype ι] (u c d : ι → ℝ)
    (hu : Function.Injective u) (hcd : ∃ i, c i ≠ 0 ∨ d i ≠ 0) :
    0 < variance (fun ω => ∑ i, (c i * gaussianRegularProcess (u i) ω +
      d i * gaussianRegularDeriv (u i) ω)) gaussianCoefficientMeasure := by
  rw [gaussianJetCombination_variance_eq_norm_sq]
  apply sq_pos_of_ne_zero
  intro hn
  have hl := norm_eq_zero.mp hn
  have hw := sech_jet_weights_eq_zero u c d hu (fun n => by
    rw [← gaussianJetCombinationL2_inner, hl, inner_zero_right])
  obtain ⟨i,hi⟩ := hcd
  exact hi.elim (fun h => h (hw.1 i)) (fun h => h (hw.2 i))

theorem gaussianRegularValues_variance_pos {ι : Type*} [Fintype ι] (u c : ι → ℝ)
    (hu : Function.Injective u) (hc : ∃ i, c i ≠ 0) :
    0 < variance (fun ω => ∑ i, c i * gaussianRegularProcess (u i) ω)
      gaussianCoefficientMeasure := by
  simpa only [zero_mul, add_zero] using
    gaussianRegularJet_variance_pos u c (fun _ => 0) hu (hc.imp (fun _ h => Or.inl h))

end KacLimitSet2611
