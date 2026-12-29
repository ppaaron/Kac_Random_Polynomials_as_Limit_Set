import KacLimitSet2611.WienerHopfBoundaryData

/-! Polynomial growth of the actual real endpoint determinant.
An L2 energy bound and the elementary inequality |t| <= 1+t^2 suffice.
No stochastic generating-function identity is assumed in these estimates. -/

open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whBoundaryL1Constant (q : ℝ) : ℝ :=
  1+4*((min 1 (1+q))⁻¹)^2

noncomputable def whBoundaryEndpointConstant (q : ℝ) : ℝ :=
  2+(|q|/Real.pi)*whBoundaryL1Constant q

noncomputable def whBoundaryFactorConstant (z : ℝ) : ℝ :=
  (1+2*|(1-z)/2| *whBoundaryEndpointConstant (z^2-1)) *
    (1+2*|((1-z)/2)*z| *whBoundaryEndpointConstant (z^2-1))

theorem whBoundaryL1Constant_pos (q : ℝ) : 0 < whBoundaryL1Constant q := by
  unfold whBoundaryL1Constant
  positivity

theorem whBoundaryEndpointConstant_pos (q : ℝ) : 0 < whBoundaryEndpointConstant q := by
  unfold whBoundaryEndpointConstant
  have := whBoundaryL1Constant_pos q
  positivity

theorem whBoundaryFactorConstant_pos (z : ℝ) : 0 < whBoundaryFactorConstant z := by
  unfold whBoundaryFactorConstant
  have := whBoundaryEndpointConstant_pos (z^2-1)
  positivity

theorem integral_norm_L2_le_mass_add_sq (L : ℝ) (hL : 0 ≤ L)
    (f : Lp ℝ 2 (whWindowMeasure L)) :
    (∫ x, ‖f x‖ ∂whWindowMeasure L) ≤ L+‖f‖^2 := by
  letI := whWindowMeasure_finite L
  have hi := integral_mono_ae ((Lp.memLp f).integrable (by norm_num)).norm
    ((integrable_const (1:ℝ)).add (Lp.memLp f).integrable_sq)
    (ae_of_all _ (fun x => by
      change ‖f x‖ ≤ 1+(f x)^2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f x|-1), sq_abs (f x), abs_nonneg (f x)]))
  change (∫ x, ‖f x‖ ∂whWindowMeasure L) ≤
    ∫ x, (1:ℝ)+(f x)^2 ∂whWindowMeasure L at hi
  rw [integral_add (integrable_const (1:ℝ)) (Lp.memLp f).integrable_sq,
    integral_const, smul_eq_mul, mul_one, whWindowMeasure_real_univ L hL, integral_sq_L2] at hi
  exact hi

theorem whBoundarySolution_norm_sq_le (L q : ℝ) (hL : 0 ≤ L) (hq : -1 < q) :
    ‖whBoundarySolution L q hq‖^2 ≤ 4*((min 1 (1+q))⁻¹)^2*L := by
  have hb := whResolvent_norm_apply_le L q hq (whBoundaryInput L)
  change ‖whBoundarySolution L q hq‖ ≤ (min 1 (1+q))⁻¹*‖whBoundaryInput L‖ at hb
  have hs := mul_self_le_mul_self (norm_nonneg _) hb
  have hh := mul_le_mul_of_nonneg_left (whBoundaryInput_norm_sq_le L hL)
    (sq_nonneg ((min 1 (1+q))⁻¹))
  nlinarith only [hs,hh]

theorem whBoundarySolution_l1_le (L q : ℝ) (hL : 0 ≤ L) (hq : -1 < q) :
    (∫ x, ‖whBoundarySolution L q hq x‖ ∂whWindowMeasure L) ≤ whBoundaryL1Constant q*L := by
  have hi := integral_norm_L2_le_mass_add_sq L hL (whBoundarySolution L q hq)
  have he := whBoundarySolution_norm_sq_le L q hL hq
  unfold whBoundaryL1Constant
  linarith

theorem whBoundaryRepresentative_abs_le (L q : ℝ) (hL : 0 ≤ L) (hq : -1 < q) (x : ℝ) :
    |whBoundaryRepresentative L q hq x| ≤ 2+(|q|/Real.pi)*whBoundaryL1Constant q*L := by
  letI := whWindowMeasure_finite L
  have hk := whKernelApply_norm_bound ((Lp.memLp (whBoundarySolution L q hq)).integrable
    (by norm_num)) x
  rw [Real.norm_eq_abs] at hk
  have hl := whBoundarySolution_l1_le L q hL hq
  have hb := hk.trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/Real.pi))
  change |whBoundaryPrimitive x-q*whKernelApply (whWindowMeasure L) (whBoundarySolution L q hq) x| ≤ _
  calc
    _ ≤ |whBoundaryPrimitive x|+|q*whKernelApply (whWindowMeasure L) (whBoundarySolution L q hq) x| :=
      abs_sub _ _
    _ = |whBoundaryPrimitive x|+|q| *|whKernelApply (whWindowMeasure L) (whBoundarySolution L q hq) x| := by
      rw [abs_mul]
    _ ≤ 2+|q| *((1/Real.pi)*(whBoundaryL1Constant q*L)) :=
      add_le_add (whBoundaryPrimitive_abs_le x) (mul_le_mul_of_nonneg_left hb (abs_nonneg q))
    _ = _ := by ring

theorem whBoundaryRepresentative_growth (L q : ℝ) (hL : 0 ≤ L) (hq : -1 < q) (x : ℝ) :
    |whBoundaryRepresentative L q hq x| ≤ whBoundaryEndpointConstant q*(1+L) := by
  have hb := whBoundaryRepresentative_abs_le L q hL hq x
  have hc := mul_nonneg (div_nonneg (abs_nonneg q) Real.pi_pos.le) (whBoundaryL1Constant_pos q).le
  unfold whBoundaryEndpointConstant
  nlinarith

theorem whBoundaryEndpoints_growth (L q : ℝ) (hL : 0 ≤ L) (hq : -1 < q) :
    |whBoundaryLeft L q hq|+|whBoundaryRight L q hq| ≤
      2*whBoundaryEndpointConstant q*(1+L) := by
  have ha := whBoundaryRepresentative_growth L q hL hq 0
  have hb := whBoundaryRepresentative_growth L q hL hq L
  change |whBoundaryRepresentative L q hq 0|+|whBoundaryRepresentative L q hq L| ≤ _
  linarith

theorem whBoundaryFactor_abs_le (L z : ℝ) (hL : 0 ≤ L) (hz : 0 < z) :
    |whBoundaryFactor L z hz| ≤ whBoundaryFactorConstant z*(1+L)^2 := by
  let q := z^2-1
  let hq := whBoundaryParameter_admissible z hz
  let A := whBoundaryLeft L q hq
  let B := whBoundaryRight L q hq
  let E := whBoundaryEndpointConstant q
  let p := (1-z)/2
  have hE : 0 < E := whBoundaryEndpointConstant_pos q
  have hs : |A|+|B| ≤ 2*E*(1+L) := whBoundaryEndpoints_growth L q hL hq
  have hf : ∀ r s : ℝ, |s| ≤ 2*E*(1+L) →
      |1+r*s| ≤ (1+2*|r| *E)*(1+L) := by
    intro r s hs'
    calc
      _ ≤ |(1:ℝ)|+|r*s| := abs_add_le _ _
      _ = 1+|r| *|s| := by rw [abs_one,abs_mul]
      _ ≤ 1+|r| *(2*E*(1+L)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hs' (abs_nonneg r))
      _ ≤ _ := by nlinarith
  have ha := hf p (A-B) ((abs_sub A B).trans hs)
  have hb := hf (p*z) (A+B) ((abs_add_le A B).trans hs)
  change |(1+p*(A-B))*(1+p*z*(A+B))| ≤ _
  rw [abs_mul]
  calc
    _ ≤ ((1+2*|p| *E)*(1+L))*((1+2*|p*z| *E)*(1+L)) :=
      mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = _ := by
      dsimp [whBoundaryFactorConstant,p,E,q]
      ring

end KacLimitSet2611
