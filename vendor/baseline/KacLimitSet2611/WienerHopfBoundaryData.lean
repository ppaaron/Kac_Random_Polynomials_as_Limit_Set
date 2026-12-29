import KacLimitSet2611.WienerHopfContinuousResolvent
import KacLimitSet2611.WienerHopfBoundaryPrimitive

/-! Actual endpoint data for the real Wiener--Hopf resolvent.
The boundary factor is the specified two-factor expression. Its stochastic
generating-function interpretation is a separate theorem, not a definition. -/

open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whBoundarySolution (L q : ℝ) (hq : -1 < q) :
    Lp ℝ 2 (whWindowMeasure L) :=
  whResolvent L q hq (whBoundaryInput L)

noncomputable def whBoundaryRepresentative (L q : ℝ) (hq : -1 < q) : ℝ → ℝ :=
  whResolventRepresentative L q hq whBoundaryPrimitive (memLp_whBoundaryPrimitive L)

noncomputable def whBoundaryLeft (L q : ℝ) (hq : -1 < q) : ℝ :=
  whBoundaryRepresentative L q hq 0

noncomputable def whBoundaryRight (L q : ℝ) (hq : -1 < q) : ℝ :=
  whBoundaryRepresentative L q hq L

theorem whBoundarySolution_solve (L q : ℝ) (hq : -1 < q) :
    whBoundarySolution L q hq + q • whOperator L (whBoundarySolution L q hq) =
      whBoundaryInput L :=
  whResolvent_solve L q hq _

theorem continuous_whBoundaryRepresentative (L q : ℝ) (hq : -1 < q) :
    Continuous (whBoundaryRepresentative L q hq) :=
  continuous_whResolventRepresentative L q hq _ _ continuous_whBoundaryPrimitive

theorem whBoundaryRepresentative_ae (L q : ℝ) (hq : -1 < q) :
    whBoundaryRepresentative L q hq =ᵐ[whWindowMeasure L] whBoundarySolution L q hq :=
  whResolventRepresentative_ae L q hq _ _

theorem whBoundaryRepresentative_solve (L q : ℝ) (hq : -1 < q) (x : ℝ) :
    whBoundaryRepresentative L q hq x +
        q*whKernelApply (whWindowMeasure L) (whBoundaryRepresentative L q hq) x =
      whBoundaryPrimitive x :=
  whResolventRepresentative_solve L q hq _ _ x

theorem whBoundaryRepresentative_unique (L q : ℝ) (hL : 0 < L) (hq : -1 < q)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 L))
    (hgae : g =ᵐ[whWindowMeasure L] whBoundarySolution L q hq) :
    EqOn g (whBoundaryRepresentative L q hq) (Icc 0 L) :=
  whResolventRepresentative_unique L q hL hq _ _ continuous_whBoundaryPrimitive g hg hgae

theorem whBoundaryLeft_eq_integral (L q : ℝ) (hq : -1 < q) :
    whBoundaryLeft L q hq =
      -q*(∫ y in Icc 0 L, whDensity y * whBoundarySolution L q hq y) := by
  change whBoundaryPrimitive 0 -
    q*(∫ y in Icc 0 L, whDensity (0-y)*whBoundarySolution L q hq y) = _
  simp only [whBoundaryPrimitive_zero, zero_sub, whDensity_even, neg_mul]

theorem whBoundaryRight_eq_integral (L q : ℝ) (hq : -1 < q) :
    whBoundaryRight L q hq = whBoundaryPrimitive L -
      q*(∫ y in Icc 0 L, whDensity (L-y)*whBoundarySolution L q hq y) := rfl

theorem whBoundaryParameter_admissible (z : ℝ) (hz : 0 < z) : -1 < z^2-1 := by
  nlinarith [sq_pos_of_pos hz]

noncomputable def whBoundaryFactor (L z : ℝ) (hz : 0 < z) : ℝ :=
  let q := z^2-1
  let hq := whBoundaryParameter_admissible z hz
  let p := (1-z)/2
  (1+p*(whBoundaryLeft L q hq-whBoundaryRight L q hq)) *
    (1+p*z*(whBoundaryLeft L q hq+whBoundaryRight L q hq))

theorem whBoundaryFactor_eq (L z : ℝ) (hz : 0 < z) :
    whBoundaryFactor L z hz =
      (1+((1-z)/2)*(whBoundaryLeft L (z^2-1) (whBoundaryParameter_admissible z hz) -
        whBoundaryRight L (z^2-1) (whBoundaryParameter_admissible z hz))) *
      (1+((1-z)/2)*z*(whBoundaryLeft L (z^2-1) (whBoundaryParameter_admissible z hz) +
        whBoundaryRight L (z^2-1) (whBoundaryParameter_admissible z hz))) := rfl

theorem whBoundaryFactor_one (L : ℝ) :
    whBoundaryFactor L 1 (by norm_num) = 1 := by
  simp [whBoundaryFactor]

end KacLimitSet2611
