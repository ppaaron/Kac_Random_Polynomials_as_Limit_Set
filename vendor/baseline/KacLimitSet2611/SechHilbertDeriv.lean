import KacLimitSet2611.SechHilbertSeries
import KacLimitSet2611.SechFeatureDeriv

/-! Term-by-term differentiation of the sech series in a real Hilbert space. -/

open Set Filter
open scoped Topology

namespace KacLimitSet2611

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem summable_sechHilbertDerivativeTerms (G : ℕ → H) (hG : ∀ n, ‖G n‖ ≤ 1) (u : ℝ) :
    Summable (fun n => sechFeatureDeriv n u • G n) := by
  apply (summable_norm_sechFeatureDeriv u).of_norm_bounded
  intro n
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hG n)

theorem hasDerivAt_sechHilbertSeries (G : ℕ → H) (hG : ∀ n, ‖G n‖ ≤ 1) (u : ℝ) :
    HasDerivAt (sechHilbertSeries G) (∑' n, sechFeatureDeriv n u • G n) u := by
  let r := (|Real.tanh u| + 1) / 2
  have htu := Real.abs_tanh_lt_one u
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have htr : |Real.tanh u| < r := by dsimp [r]; linarith
  have htan : Continuous Real.tanh := by
    rw [show Real.tanh = (fun v => Real.sinh v / Real.cosh v) from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun v => (Real.cosh_pos v).ne')
  have hopen : IsOpen {x : ℝ | |Real.tanh x| < r} := isOpen_lt htan.abs continuous_const
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hopen u htr
  have hsum := (summable_geometric_of_lt_one hr hr1).add
    (summable_monomial_derivative_norm_bound hr hr1)
  unfold sechHilbertSeries
  apply hasDerivAt_tsum_of_isPreconnected (y₀ := u) (y := u)
    (g := fun n x => sechFeature n x • G n) (g' := fun n x => sechFeatureDeriv n x • G n)
    hsum Metric.isOpen_ball
    (convex_ball u δ).isPreconnected
  · intro n x _
    exact (hasDerivAt_sechFeature n x).smul_const (G n)
  · intro n x hx
    rw [norm_smul]
    have hxr : |Real.tanh x| < r := hsub hx
    exact (mul_le_of_le_one_right (norm_nonneg _) (hG n)).trans (norm_sechFeatureDeriv_le hxr.le n)
  · exact Metric.mem_ball_self hδ
  · exact summable_sechHilbertSeries G hG u
  · exact Metric.mem_ball_self hδ

end KacLimitSet2611
