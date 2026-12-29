import KacLimitSet2611.PolynomialCriticalCounts
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The potential is the actual integral from zero. Its nondegenerate
minima and maxima are classified by the signs at its critical roots. -/
open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def polynomialPotential (p : ℝ[X]) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, p.eval t

theorem hasDerivAt_polynomialPotential (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (polynomialPotential p) (p.eval x) x :=
  intervalIntegral.integral_hasDerivAt_right (p.continuous.intervalIntegrable _ _)
    (p.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) p.continuous.continuousAt

theorem deriv_polynomialPotential (p : ℝ[X]) :
    deriv (polynomialPotential p) = fun x => p.eval x :=
  funext (fun x => (hasDerivAt_polynomialPotential p x).deriv)

theorem deriv_deriv_polynomialPotential (p : ℝ[X]) (x : ℝ) :
    deriv (deriv (polynomialPotential p)) x=p.derivative.eval x := by
  rw [deriv_polynomialPotential]
  exact p.deriv

noncomputable def polynomialPotentialNondegenerateExtrema (p : ℝ[X]) (rising : Bool) : Set ℝ :=
  if rising then
    {x | IsLocalMin (polynomialPotential p) x ∧ 0<deriv (deriv (polynomialPotential p)) x}
  else
    {x | IsLocalMax (polynomialPotential p) x ∧ deriv (deriv (polynomialPotential p)) x<0}

theorem polynomialPotentialNondegenerateExtrema_eq_roots_filter
    {p : ℝ[X]} (hp : p.Separable) (rising : Bool) :
    polynomialPotentialNondegenerateExtrema p rising =
      ↑(p.roots.toFinset.filter (fun x => decide (0<p.derivative.eval x)=rising)) := by
  ext x
  rw [Finset.mem_coe,Finset.mem_filter,Multiset.mem_toFinset,mem_roots hp.ne_zero]
  cases rising
  · simp only [polynomialPotentialNondegenerateExtrema,Bool.false_eq_true,if_false,mem_setOf_eq,
      deriv_deriv_polynomialPotential,decide_eq_false_iff_not]
    constructor
    · rintro ⟨hM,hD⟩
      refine ⟨?_,not_lt_of_ge hD.le⟩
      change p.eval x=0
      simpa only [deriv_polynomialPotential] using hM.deriv_eq_zero
    · rintro ⟨hR,hD⟩
      have hlt : p.derivative.eval x<0 := lt_of_le_of_ne (le_of_not_gt hD)
        (separablePolynomial_derivative_eval_ne_zero hp hR)
      have hD' : deriv (deriv (polynomialPotential p)) x<0 := by
        rwa [deriv_deriv_polynomialPotential]
      have hZ : deriv (polynomialPotential p) x=0 := (deriv_polynomialPotential p).symm ▸ hR
      exact ⟨isLocalMax_of_deriv_deriv_neg hD' hZ (hasDerivAt_polynomialPotential p x).continuousAt,hlt⟩
  · simp only [polynomialPotentialNondegenerateExtrema,if_true,mem_setOf_eq,
      deriv_deriv_polynomialPotential,decide_eq_true_eq]
    constructor
    · rintro ⟨hM,hD⟩
      refine ⟨?_,hD⟩
      change p.eval x=0
      simpa only [deriv_polynomialPotential] using hM.deriv_eq_zero
    · rintro ⟨hR,hD⟩
      have hD' : 0<deriv (deriv (polynomialPotential p)) x := by
        rwa [deriv_deriv_polynomialPotential]
      have hZ : deriv (polynomialPotential p) x=0 := (deriv_polynomialPotential p).symm ▸ hR
      exact ⟨isLocalMin_of_deriv_deriv_pos hD' hZ (hasDerivAt_polynomialPotential p x).continuousAt,hD⟩

theorem polynomialPotential_extrema_count_half_error
    {p : ℝ[X]} (hp : p.Separable) (rising : Bool) :
    |((polynomialPotentialNondegenerateExtrema p rising).ncard:ℝ)-
      (realRootCount p univ:ℝ)/2|≤1/2 := by
  rw [polynomialPotentialNondegenerateExtrema_eq_roots_filter hp,Set.ncard_coe_finset]
  exact polynomialCriticalSignCount_half_error hp rising

end KacLimitSet2611
