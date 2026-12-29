import KacSecondMomentLimitSet.LocalBlockCompression
import KacSecondMomentLimitSet.PolynomialPieceAssembly
import KacSecondMomentLimitSet.ExponentialLatticeSum

set_option autoImplicit false

open Polynomial Metric Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 2000000 in
theorem finite_block_compression_on_interval {ι : Type*} (B : Finset ι)
    (a : ι → ℕ → ℝ) (l n : ι → ℕ) (m A ω : ι → ℝ)
    {w ρ c d Λ : ℝ} (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hcd : c ≤ d) (q : ℕ)
    (hm : ∀ i ∈ B, 0 < m i) (hA : ∀ i ∈ B, 0 ≤ A i)
    (hω : ∀ i ∈ B, 0 ≤ ω i) (hAω : ∀ i ∈ B, A i ≤ Real.exp (ω i))
    (hDegree : ∀ i ∈ B, ((l i + n i : ℕ) : ℝ) ≤ 2 * m i)
    (hPrefix : ∀ i ∈ B, ∀ k ≤ n i, |∑ j ∈ range (k + 1), a i j| ≤ A i * Real.sqrt (m i))
    (hSupport : ∀ i ∈ B, m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) + 1 ≤ c - ρ)
    (hAvoid : ∀ i ∈ B, ∀ x ∈ Icc c d, x ∉ Icc
      ((1 / 2) * Real.log (m i) - shallowCompressionWidth (ω i) w - 2 * ρ)
      ((1 / 2) * Real.log (m i) + deepCompressionWidth q (blockTaylorConstant q) (ω i) w + 2 * ρ))
    (hLattice : ∀ u : ℝ, (∑ i ∈ B, Real.exp (-|u - (1 / 2) * Real.log (m i)|)) ≤ Λ) :
    ∃ P : ℝ[X], P.natDegree ≤ q ∧ ∀ z ∈ closedRealTube c d ρ,
      0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖(∑ i ∈ B, (Complex.cosh z)⁻¹ * (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)) -
        (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤ Λ * Real.exp (-w) := by
  classical
  have hEach (i : B) := real_block_compression_on_interval (hm i i.property) (hA i i.property)
    (hω i i.property) (hAω i i.property) hw hρ hcd q (hDegree i i.property)
    (hPrefix i i.property) (hSupport i i.property) (hAvoid i i.property)
  choose P hPdegree hP using hEach
  let F (i : B) (z : ℂ) := (Complex.cosh z)⁻¹ *
    (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)
  let M (z : ℂ) := (Complex.cosh z)⁻¹
  let W (i : B) (z : ℂ) := Real.exp (-w) * Real.exp (-|z.re - (1 / 2) * Real.log (m i)|)
  let Z : Set ℂ := {z | z ∈ closedRealTube c d ρ ∧ 0 ≤ z.re ∧ |z.im| ≤ 1 / 4}
  have hError : ∀ z ∈ Z, ∀ i : B,
      ‖F i z - M z * (P i).eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤ W i z := by
    intro z hz i
    simpa only [F, M, W, mul_sub] using hP i z hz.1 hz.2.1 hz.2.2
  have hWeights : ∀ z ∈ Z, (∑ i ∈ (univ : Finset B), W i z) ≤ Λ * Real.exp (-w) := by
    intro z hz
    have hSum : (∑ i : B, Real.exp (-|z.re - (1 / 2) * Real.log (m i)|)) =
        ∑ i ∈ B, Real.exp (-|z.re - (1 / 2) * Real.log (m i)|) := by
      simpa only using (Finset.sum_coe_sort B (fun i => Real.exp (-|z.re - (1 / 2) * Real.log (m i)|)))
    calc
      _ = Real.exp (-w) * ∑ i ∈ B, Real.exp (-|z.re - (1 / 2) * Real.log (m i)|) := by
        dsimp only [W]
        rw [← mul_sum, hSum]
      _ ≤ Real.exp (-w) * Λ := mul_le_mul_of_nonneg_left (hLattice z.re) (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨S, hSdegree, hS⟩ := real_polynomial_piece_assembly (univ : Finset B) univ P
    (fun i _ => hPdegree i) F M Complex.tanh W Z (Λ * Real.exp (-w)) (by
      intro z hz i hi
      simpa only [Finset.mem_univ, if_true] using hError z hz i) hWeights
  refine ⟨S, hSdegree, ?_⟩
  intro z hz hx hy
  have hh := hS z ⟨hz, hx, hy⟩
  have hSum : (∑ i : B, F i z) = ∑ i ∈ B, (Complex.cosh z)⁻¹ *
      (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z) := by
    simpa only [F] using (Finset.sum_coe_sort B (fun i => (Complex.cosh z)⁻¹ *
      (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)))
  rw [hSum] at hh
  exact hh

theorem logarithmic_centers_lattice_budget (B : Finset (Bool × ℕ)) (m : (Bool × ℕ) → ℝ)
    {τ L : ℝ} (hL : 0 < L)
    (hCenters : ∀ i ∈ B, (1 / 2) * Real.log (m i) = τ + L * (i.2 : ℝ)) (u : ℝ) :
    (∑ i ∈ B, Real.exp (-|u - (1 / 2) * Real.log (m i)|)) ≤
      2 * Real.exp L * (1 + 2 / L) := by
  have hSum : (∑ i ∈ B, Real.exp (-|u - (1 / 2) * Real.log (m i)|)) =
      ∑ i ∈ B, Real.exp (-(1 : ℝ) * |(u - τ) - L * (i.2 : ℝ)|) := by
    apply sum_congr rfl
    intro i hi
    rw [hCenters i hi]
    have hArg : u - (τ + L * (i.2 : ℝ)) = (u - τ) - L * (i.2 : ℝ) := by ring
    rw [hArg, neg_one_mul]
  rw [hSum]
  simpa only [one_mul] using signed_finite_exponential_lattice_sum B (by norm_num : (0 : ℝ) < 1) hL (u - τ)

end KacSecondMomentLimitSet
