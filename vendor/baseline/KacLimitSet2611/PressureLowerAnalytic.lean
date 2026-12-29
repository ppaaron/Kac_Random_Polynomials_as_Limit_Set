import KacLimitSet2611.AnalyticIntervalBound
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! A local polynomial bound on an analytic determinant ratio suffices
to recover its lower pressure from the bulk pressure. -/
open Filter Set
open scoped Topology Polynomial

namespace KacLimitSet2611

private theorem tendsto_polynomial_mul_exp_neg (C α : ℝ) (hα : 0 < α) (k : ℕ) :
    Tendsto (fun L : ℝ => C*(1+L)^k*Real.exp (-α*L)) atTop (𝓝 0) := by
  let p : ℝ[X] := Polynomial.C C*(1+Polynomial.C α⁻¹*Polynomial.X)^k
  have h := p.tendsto_div_exp_atTop.comp (tendsto_id.const_mul_atTop hα)
  refine h.congr ?_
  intro L
  simp only [Function.comp_apply, id_eq, p, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    inv_mul_cancel_left₀ hα.ne', div_eq_mul_inv, neg_mul, Real.exp_neg]

theorem eventually_lower_pressure_of_analytic_ratio (P : ℝ → ℝ) (U V : ℝ → ℝ → ℝ)
    (F : ℝ → ℂ → ℂ) (c : ℝ) (hc : 0 < c) (k : ℕ)
    (hU : ∀ L > 0, ∀ q > 0, 0 < U L q) (hV : ∀ L > 0, ∀ q > 0, 0 < V L q)
    (hUm : ∀ L > 0, MonotoneOn (U L) (Ioi 0))
    (hVm : ∀ L > 0, MonotoneOn (V L) (Ioi 0))
    (hBulk : ∀ q > 0, Tendsto (fun L : ℝ => Real.log (V L q)/L) atTop (𝓝 (P q)))
    (hRatio : ∀ L > 0, ∀ q : ℝ, 0 < q → F L (q:ℂ) = ((U L q/V L q : ℝ):ℂ))
    (hF0 : ∀ L > 0, F L 0 = 1)
    (hAnalytic : ∀ L > 0, DifferentiableOn ℂ (F L) {z | -c < z.re})
    (hBound : ∀ M > (0:ℝ), ∃ C ≥ 1, ∀ᶠ L : ℝ in atTop,
      ∀ z : ℂ, -c < z.re → ‖z‖ ≤ M → ‖F L z‖ ≤ C*(1+L)^k)
    {b ε : ℝ} (hb : 0 < b) (hP : ContinuousAt P b) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, P b-ε ≤ Real.log (U L b)/L := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hP (ε/4) (by positivity)
  let d := min (b/2) (δ/2)
  let a := b-d
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have ha : 0 < a := by
    dsimp only [a]
    linarith [min_le_left (b/2) (δ/2)]
  have hab : a < b := by dsimp only [a]; linarith
  have hnear : dist a b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hab)]
    dsimp only [a]
    linarith [min_le_right (b/2) (δ/2)]
  have hPa : P b-ε/4 < P a := by
    have h := hcont hnear
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have hLower : ∀ᶠ L in atTop, P b-ε/2 < Real.log (V L a)/L :=
    (tendsto_order.mp (hBulk a ha)).1 _ (by linarith)
  obtain ⟨η,hη,hη',hEllipse⟩ := exists_analytic_interval_bound ha hab hc
  obtain ⟨C,hC,hUniform⟩ := hBound (a+b+c/2) (by positivity)
  let α := ε*η/2
  have hα : 0 < α := by dsimp only [α]; positivity
  have hdecay : ∀ᶠ L in atTop, C*(1+L)^k*Real.exp (-α*L) < 1 :=
    (tendsto_order.mp (tendsto_polynomial_mul_exp_neg C α hα k)).2 _ zero_lt_one
  filter_upwards [eventually_gt_atTop (0:ℝ),hLower,hUniform,hdecay] with L hL hvl hFL hexp
  by_contra! hu
  have hr (q : ℝ) (hq : q ∈ Icc a b) :
      ‖F L (q:ℂ)‖ ≤ Real.exp (-(ε/2)*L) := by
    have hq0 : 0 < q := ha.trans_le hq.1
    have hUp := Real.log_le_log (hU L hL q hq0) (hUm L hL hq0 hb hq.2)
    have hVp := Real.log_le_log (hV L hL a ha) (hVm L hL ha hq0 hq.1)
    have huv := (div_lt_iff₀ hL).mp hu
    have hvv := (lt_div_iff₀ hL).mp hvl
    have hpos := div_pos (hU L hL q hq0) (hV L hL q hq0)
    rw [hRatio L hL q hq0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div (hU L hL q hq0).ne' (hV L hL q hq0).ne']
    linarith
  have hrd := hEllipse (F L) (Real.exp (-(ε/2)*L)) (C*(1+L)^k)
    ((hAnalytic L hL).mono (fun _ hz => hz.1)) hFL hr
  rw [hF0 L hL, norm_one] at hrd
  have hE : Real.exp (-(ε/2)*L)^η = Real.exp (-α*L) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    dsimp only [α]
    ring
  have hB : 1 ≤ C*(1+L)^k :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith : 1 ≤ 1+L))
  have hE' : (C*(1+L)^k)^(1-η) ≤ C*(1+L)^k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB (show 1-η ≤ 1 by linarith)
  have hce := hrd.trans (mul_le_mul_of_nonneg_left hE' (by positivity))
  rw [hE, mul_comm] at hce
  exact (not_le_of_gt hexp) hce

end KacLimitSet2611
