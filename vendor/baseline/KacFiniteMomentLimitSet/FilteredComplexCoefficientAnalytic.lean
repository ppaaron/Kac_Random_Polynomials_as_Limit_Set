import KacFiniteMomentLimitSet.FilteredComplexCoefficients

set_option autoImplicit false

open Polynomial Finset Set Metric

namespace KacFiniteMomentLimitSet

theorem complexEulerTransportCoefficient_analytic (j q : ℕ) {z : ℂ}
    (hRe : 0 ≤ z.re) (hIm : |z.im| ≤ 1 / 4) :
    AnalyticAt ℂ (complexEulerTransportCoefficient j q) z := by
  have hTanh : AnalyticAt ℂ Complex.tanh z :=
    Complex.analyticAt_sinh.div Complex.analyticAt_cosh (complex_cosh_strip_ne_zero hRe hIm)
  exact (Complex.analyticAt_cosh.pow (2 * j + 1)).mul
    (hTanh.aeval_polynomial (eulerTransportPolynomial j q))

theorem filteredComplexJetCoefficient_analytic (k : ℕ) (P : ℝ[X]) (q : ℕ) {z : ℂ}
    (hRe : 0 ≤ z.re) (hIm : |z.im| ≤ 1 / 4) (hV : 0 < (filteredComplexVariance P z).re) :
    AnalyticAt ℂ (filteredComplexJetCoefficient k P q) z := by
  have hNumerator : AnalyticAt ℂ
      (fun w : ℂ => ∑ j ∈ range (k + 1), (P.coeff j : ℂ) * complexEulerTransportCoefficient j q w) z :=
    (range (k + 1)).analyticAt_fun_sum (fun j _ =>
      analyticAt_const.mul (complexEulerTransportCoefficient_analytic j q hRe hIm))
  have hSqrt := ((Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) _ (Or.inl hV)).comp
    (f := filteredComplexVariance P) (x := z) (filteredComplexVariance_analytic P hRe hIm)
  have hNe : Complex.sqrt (filteredComplexVariance P z) ≠ 0 := by
    intro hZero
    have hSquare := complex_sqrt_square (filteredComplexVariance P z)
    rw [hZero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hSquare
    have hVar : filteredComplexVariance P z = 0 := hSquare.symm
    rw [hVar, Complex.zero_re] at hV
    exact lt_irrefl _ hV
  exact hNumerator.div hSqrt hNe

theorem filteredComplexJetCoefficient_uniform_derivatives (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧
      (∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
        ∀ q : ℕ, ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ → AnalyticAt ℂ (filteredComplexJetCoefficient k P q) z) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
        ∀ q : ℕ, q ≤ k → ∀ z : ℂ, ‖z - (u : ℂ)‖ ≤ ρ →
          ‖iteratedDeriv n (filteredComplexJetCoefficient k P q) z‖ ≤ C := by
  obtain ⟨rB, B, hrB, hrB₁, hB, hBound⟩ := filteredComplexJetCoefficient_uniform_bound k
  obtain ⟨rA, hrA, hrA₁, hBranch⟩ := filteredComplexVariance_uniform_neighborhood k
  let r : ℝ := min rB rA
  have hr : 0 < r := lt_min hrB hrA
  have hrB' : r ≤ rB := min_le_left _ _
  have hrA' : r ≤ rA := min_le_right _ _
  have hAnalytic (P : ℝ[X]) (hP : P ≠ 0) (hDegree : P.natDegree ≤ k)
      (u : ℝ) (hu : 2 ≤ u) (q : ℕ) (z : ℂ) (hz : ‖z - (u : ℂ)‖ ≤ r) :
      AnalyticAt ℂ (filteredComplexJetCoefficient k P q) z := by
    have hGeometry := complex_disk_real_geometry hu (hz.trans (hrA'.trans (hrA₁.trans (by norm_num))))
    have hLower := (hBranch P hP hDegree u hu z (hz.trans hrA')).2.1
    exact filteredComplexJetCoefficient_analytic k P q hGeometry.1 hGeometry.2.1
      ((half_pos (filteredGaussianVariance_positive hP hu)).trans_le hLower)
  refine ⟨r / 4, by positivity, ?_, ?_, ?_⟩
  · linarith only [hrB', hrB₁, hr]
  · intro P hP hDegree u hu q z hz
    exact hAnalytic P hP hDegree u hu q z (hz.trans (by linarith only [hr]))
  · intro n
    refine ⟨(n.factorial : ℝ) * B / (r / 2) ^ n, by positivity, ?_⟩
    intro P hP hDegree u hu q hq z hz
    have hDisk : closedBall z (r / 2) ⊆ closedBall (u : ℂ) r := by
      intro w hw
      apply mem_closedBall_iff_norm.mpr
      have hTriangle : ‖w - (u : ℂ)‖ ≤ ‖w - z‖ + ‖z - (u : ℂ)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (w - z) (z - (u : ℂ))
      have hw' := mem_closedBall_iff_norm.mp hw
      linarith only [hTriangle, hw', hz, hr]
    have hPath : AnalyticOnNhd ℂ (filteredComplexJetCoefficient k P q) (closedBall z (r / 2)) := by
      intro w hw
      exact hAnalytic P hP hDegree u hu q w (mem_closedBall_iff_norm.mp (hDisk hw))
    have hDiff : DiffContOnCl ℂ (filteredComplexJetCoefficient k P q) (ball z (r / 2)) := by
      apply DifferentiableOn.diffContOnCl
      simpa only [closure_ball z (by positivity : (r / 2) ≠ 0)] using hPath.differentiableOn
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) hDiff
    intro w hw
    exact hBound P hP hDegree u hu q hq w
      ((mem_closedBall_iff_norm.mp (hDisk (sphere_subset_closedBall hw))).trans hrB')

end KacFiniteMomentLimitSet
