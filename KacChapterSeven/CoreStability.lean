import KacChapterSeven.CoreCount
import KacLimitSet2611.KacSechIntervalCount
import KacLimitSet2611.IntervalZeroStability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def JetClose (f g : ℝ → ℝ) (t u : ℝ) :=
  |f t - g t| ≤ u ∧ |deriv f t - deriv g t| ≤ u

theorem JetClose.symm {f g : ℝ → ℝ} {t u : ℝ} (h : JetClose f g t u) :
    JetClose g f t u := by
  unfold JetClose
  rw [abs_sub_comm (g t),abs_sub_comm (deriv g t)]
  exact h

theorem JetClose.trans {f g p : ℝ → ℝ} {t u v : ℝ} (h : JetClose f g t u)
    (k : JetClose g p t v) : JetClose f p t (u+v) :=
  ⟨(abs_sub_le _ _ _).trans (add_le_add h.1 k.1),
    (abs_sub_le _ _ _).trans (add_le_add h.2 k.2)⟩

theorem JetClose.mono {f g : ℝ → ℝ} {t u v : ℝ} (h : JetClose f g t u)
    (hu : u ≤ v) : JetClose f g t v := ⟨h.1.trans hu,h.2.trans hu⟩

theorem jet_count_eq {n : ℕ} {u g : Path} {T a b : ℝ}
    (ht : 0 < T) (hab : a ≤ b) (h : JetSafe T a b g)
    (hc : ∀ t ∈ Icc a b, JetClose (fun r => gaussianRegularProcess r g)
      (kacSechEval u n) t (jetScale T/2)) :
    realRootCount (kacPolynomial u n) (Icc (Real.tanh a) (Real.tanh b)) =
      gaussianIntervalZeroCount a b g := by
  have hp : 0 < jetScale T := by unfold jetScale; positivity
  have hh : jetScale T / 2 < jetScale T := half_lt_self hp
  have hu : kacPolynomial u n ≠ 0 := by
    intro hzero
    have hv := (hc a ⟨le_rfl,hab⟩).1
    rw [kacSechEval,← kacPolynomial_eval,hzero,Polynomial.eval_zero,mul_zero,sub_zero] at hv
    exact (hh.trans h.1).not_ge hv
  rw [←ncard_kacSechEval_interval_eq_realRootCount hu]
  exact (interval_ncard_eq_of_small_value_derivative_perturbation hp
    (gaussianRegularProcess_continuous _) (differentiable_kacSechEval _ _).continuous
    h.1 h.2.1 (fun t ht => ((hc t ht).1).trans_lt hh)
      (fun t ht => ((hc t ht).2).trans_lt hh) h.2.2).symm

end KacChapterSeven
