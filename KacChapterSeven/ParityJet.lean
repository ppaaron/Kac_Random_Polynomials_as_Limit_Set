import KacChapterSeven.ParitySeries
import KacChapterSeven.CoreStability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def clockProcess (x : Path) (u : ℝ) := gaussianRegularProcess (gapClock u) x

theorem clockProcess_deriv (x : Path) (u : ℝ) :
    HasDerivAt (clockProcess x)
      (deriv (fun v => gaussianRegularProcess v x) (gapClock u)*Real.tanh (2*u)) u :=
  (gaussianRegularProcess_analytic x (gapClock u) (mem_univ _)).differentiableAt.hasDerivAt.comp
    u (gapClock_derivative _)

theorem clockProcess_size {x : Path} {a M u : ℝ}
    (ha : gapClock u ∈ Icc a (a+1)) (h : x ∉ gapNormBad a M) :
    |clockProcess x u| ≤ 2*M ∧ |deriv (clockProcess x) u| ≤ M := by
  have hc := gapNormBad_good h ha
  refine ⟨hc.1,?_⟩
  rw [(clockProcess_deriv _ _).deriv,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans hc.2

theorem parity_jet_basic {u M : ℝ} (hu : 1 ≤ u) (hM : 0 ≤ M)
    {X Y : ℝ → ℝ} (hX : DifferentiableAt ℝ X u) (hY : DifferentiableAt ℝ Y u)
    (hx : |X u| ≤ 2*M ∧ |deriv X u| ≤ M) (hy : |Y u| ≤ 2*M ∧ |deriv Y u| ≤ M) :
    JetClose X (fun t => wMain t * X t + wCross t * Y t) u (10 * Real.exp (-u) * M) := by
  obtain ⟨hm,hm1,hc,hc1,he⟩ := parity_weight_bounds (show 0 ≤ u by linarith)
  obtain ⟨ht,ht',hr⟩ := gapClock_speed hu
  have h1 : |1-wMain u| ≤ Real.exp (-u) := by rw [abs_of_nonneg (by linarith)]; exact he
  have h2 : |wCross u| ≤ Real.exp (-u) := (abs_of_nonneg hc).trans_le hc1
  have h3 : |wMain u*(1-Real.tanh (2*u))| ≤ 2*Real.exp (-u) := by
    rw [abs_mul,abs_of_nonneg hm,abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (by linarith) hm1).trans hr
  have h4 : |wCross u*(-1-Real.tanh (2*u))| ≤ Real.exp (-u)*2 := by
    rw [abs_mul]
    exact mul_le_mul h2 (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _) (by positivity)
  constructor
  · rw [show X u - (wMain u * X u + wCross u * Y u) =
        (1-wMain u)*X u - wCross u*Y u by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul h1 hx.1 (abs_nonneg _) (by positivity))
      (mul_le_mul h2 hy.1 (abs_nonneg _) (by positivity))).trans ?_
    nlinarith [mul_nonneg (Real.exp_pos (-u)).le hM]
  have hv := ((wMain_deriv u).mul hX.hasDerivAt).add ((wCross_deriv u).mul hY.hasDerivAt)
  change |deriv X u - deriv (wMain * X + wCross * Y) u| ≤ _
  rw [hv.deriv,show deriv X u - (wMain u * (1 - Real.tanh (2 * u)) * X u + wMain u * deriv X u +
      (wCross u * (-1 - Real.tanh (2 * u)) * Y u + wCross u * deriv Y u)) =
    (1-wMain u)*deriv X u - wMain u*(1-Real.tanh (2*u))*X u -
      (wCross u*(-1-Real.tanh (2*u))*Y u + wCross u*deriv Y u) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_)
  rw [abs_mul (1-_),abs_mul (_*_) (X u),abs_mul (_*_) (Y u),abs_mul _ (deriv Y u)]
  refine (add_le_add (add_le_add (mul_le_mul h1 hx.2 (abs_nonneg _) (by positivity))
    (mul_le_mul h3 hx.1 (abs_nonneg _) (by positivity)))
    (add_le_add (mul_le_mul h4 hy.1 (abs_nonneg _) (by positivity))
    (mul_le_mul h2 hy.2 (abs_nonneg _) (by positivity)))).trans_eq ?_
  ring

end KacChapterSeven
