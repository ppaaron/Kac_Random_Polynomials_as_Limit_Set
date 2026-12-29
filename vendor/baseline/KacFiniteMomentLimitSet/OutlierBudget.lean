import KacFiniteMomentLimitSet.ExponentialBudget
import KacFiniteMomentLimitSet.MomentReduction

set_option autoImplicit false

/-! The logarithmic outlier budget in Appendix B.10, including its
one-variable tail estimate. Thresholds are written with a real power 1/2. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology

namespace KacFiniteMomentLimitSet

noncomputable def outlierCost (a τ x : ℝ) : ℝ :=
  if τ < |x| then a + Real.log (|x| / τ) else 0

theorem measurable_outlierCost (a τ : ℝ) : Measurable (outlierCost a τ) := by
  unfold outlierCost
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
    (measurable_const.add ((measurable_id.abs.div_const τ).log)) measurable_const

theorem outlierCost_exp_le {a τ p θ : ℝ} (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hθp : θ ≤ p) (hp : 0 ≤ p) (x : ℝ) :
    Real.exp (θ * outlierCost a τ x) ≤
      1 + Real.exp (θ * a) * (|x| ^ p / τ ^ p) := by
  by_cases hx : τ < |x|
  · have hr : 0 < |x| / τ := div_pos (hτ.trans hx) hτ
    have hr₁ : 1 ≤ |x| / τ := (one_le_div hτ).mpr hx.le
    have he : Real.exp (θ * Real.log (|x| / τ)) = (|x| / τ) ^ θ := by
      rw [Real.rpow_def_of_pos hr]
      congr 1
      ring
    have hrpow : (|x| / τ) ^ θ ≤ (|x| / τ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hr₁ hθp
    rw [outlierCost, if_pos hx, mul_add, Real.exp_add, he]
    have h : Real.exp (θ * a) * (|x| / τ) ^ θ ≤
        Real.exp (θ * a) * (|x| ^ p / τ ^ p) := by
      rw [← Real.div_rpow (abs_nonneg x) hτ.le]
      exact mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
    linarith
  · rw [outlierCost, if_neg hx, mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (Real.rpow_nonneg hτ.le p)))

theorem outlierCost_mgf_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a τ p θ : ℝ}
    (hτ : 0 < τ) (hθ : 0 ≤ θ) (hθp : θ ≤ p) (hp : 0 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    Integrable (fun x => Real.exp (θ * outlierCost a τ x)) ν ∧
      mgf (outlierCost a τ) ν θ ≤
        1 + Real.exp (θ * a) / τ ^ p * (∫ x : ℝ, |x| ^ p ∂ν) := by
  let f (x : ℝ) := Real.exp (θ * outlierCost a τ x)
  let g (x : ℝ) := 1 + Real.exp (θ * a) * (|x| ^ p / τ ^ p)
  have hg : Integrable g ν := (integrable_const 1).add ((hM.div_const _).const_mul _)
  have hf : Integrable f ν := hg.mono'
    (((measurable_outlierCost a τ).const_mul θ).exp.aestronglyMeasurable)
    (ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact outlierCost_exp_le hτ hθ hθp hp.le x))
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ x, g x ∂ν := integral_mono hf hg (outlierCost_exp_le hτ hθ hθp hp.le)
    _ = _ := by
      dsimp [g]
      rw [integral_add (integrable_const 1) ((hM.div_const _).const_mul _),
        integral_const_mul, integral_div]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring

noncomputable def outlierThreshold (L : ℝ) (i : ℕ) : ℝ :=
  L * ((i : ℝ) + 1) ^ (1 / 2 : ℝ)

noncomputable def logarithmicOutlierCost (L : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  outlierCost (1 + Real.log ((i : ℝ) + 1)) (outlierThreshold L i) x

theorem outlierThreshold_pos {L : ℝ} (hL : 0 < L) (i : ℕ) :
    0 < outlierThreshold L i := mul_pos hL (Real.rpow_pos_of_pos (by positivity) _)

theorem outlier_budget_coefficient {L p θ : ℝ} (hL : 0 < L) (i : ℕ) :
    Real.exp (θ * (1 + Real.log ((i : ℝ) + 1))) / (outlierThreshold L i) ^ p =
      (Real.exp θ / L ^ p) * ((i : ℝ) + 1) ^ (θ - p / 2) := by
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have hE : Real.exp (θ * Real.log ((i : ℝ) + 1)) = ((i : ℝ) + 1) ^ θ := by
    rw [Real.rpow_def_of_pos hi]
    congr 1
    ring
  rw [mul_add, mul_one, Real.exp_add, hE, outlierThreshold,
    Real.mul_rpow hL.le (Real.rpow_nonneg hi.le _), ← Real.rpow_mul hi.le]
  rw [show (1 / 2 : ℝ) * p = p / 2 by ring, Real.rpow_sub hi]
  ring

theorem summable_outlier_budget_coefficients {L p θ : ℝ}
    (hL : 0 < L) (hθ : θ < p / 2 - 1) :
    Summable (fun i : ℕ => Real.exp (θ * (1 + Real.log ((i : ℝ) + 1))) /
      (outlierThreshold L i) ^ p) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (show θ - p / 2 < -1 by linarith))
  simp only [Nat.cast_add, Nat.cast_one] at hs
  simpa only [outlier_budget_coefficient hL] using hs.mul_left (Real.exp θ / L ^ p)

/-- Uniform exponential budget over finite rows. Reversing each row merely
permutes its iid coordinates, so this is the moment assertion of B.10. -/
theorem uniform_logarithmic_outlier_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p θ : ℝ}
    (hL : 0 < L) (hp : 2 < p) (hθ : 0 < θ) (hθp : θ < p / 2 - 1)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ξ => Real.exp (θ * ∑ i ∈ range n,
        logarithmicOutlierCost L i (ξ i))) (KacLimitSet2611.iidCoefficientMeasure ν) ∧
      (∫ ξ, Real.exp (θ * ∑ i ∈ range n, logarithmicOutlierCost L i (ξ i))
        ∂KacLimitSet2611.iidCoefficientMeasure ν) ≤ C := by
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let M := ∫ x : ℝ, |x| ^ p ∂ν
  let a (i : ℕ) := Real.exp (θ * (1 + Real.log ((i : ℝ) + 1))) /
    (outlierThreshold L i) ^ p * M
  let W (i : ℕ) (ξ : ℕ → ℝ) := logarithmicOutlierCost L i (ξ i)
  have hMp : 0 ≤ M := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p)
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg
    (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (outlierThreshold_pos hL i).le p)) hMp
  have hSa : Summable a := (summable_outlier_budget_coefficients hL hθp).mul_right M
  have hmeas (i : ℕ) : Measurable (logarithmicOutlierCost L i) :=
    measurable_outlierCost _ _
  have hWind : iIndepFun W P := (KacLimitSet2611.iidCoefficient_independent ν).comp
    (logarithmicOutlierCost L) hmeas
  have hWmeas (i : ℕ) : Measurable (W i) := (hmeas i).comp (measurable_pi_apply i)
  have hOne (i : ℕ) : Integrable (fun ξ => Real.exp (θ * W i ξ)) P ∧
      mgf (W i) P θ ≤ 1 + a i := by
    have hν := outlierCost_mgf_le (a := 1 + Real.log ((i : ℝ) + 1))
      (outlierThreshold_pos hL i) hθ.le (by linarith : θ ≤ p) (by linarith : 0 < p) hM
    have hLaw := KacLimitSet2611.iidCoefficient_hasLaw ν i
    have hEval : MeasurePreserving (fun ξ : ℕ → ℝ => ξ i) P ν :=
      ⟨measurable_pi_apply i, hLaw.map_eq⟩
    have hMapI : Integrable (fun x => Real.exp (θ * logarithmicOutlierCost L i x))
        (P.map (fun ξ : ℕ → ℝ => ξ i)) := by
      rw [hEval.map_eq]
      exact hν.1
    refine ⟨hMapI.comp_measurable hEval.measurable, ?_⟩
    have he := hLaw.integral_comp (((hmeas i).const_mul θ).exp.aestronglyMeasurable)
    change (∫ ξ, Real.exp (θ * logarithmicOutlierCost L i (ξ i)) ∂P) ≤ _
    calc
      _ = ∫ x : ℝ, Real.exp (θ * logarithmicOutlierCost L i x) ∂ν := he
      _ ≤ _ := hν.2
  refine ⟨Real.exp (∑' i, a i), Real.exp_pos _, ?_⟩
  intro n
  have h := independent_exponential_budget hWind hWmeas (range n) θ a
    (fun i _ => (hOne i).1) (fun i _ => (hOne i).2)
  refine ⟨h.1, h.2.trans (Real.exp_le_exp.mpr ?_)⟩
  exact Summable.sum_le_tsum (range n) (fun i _ => ha i) hSa

end KacFiniteMomentLimitSet
