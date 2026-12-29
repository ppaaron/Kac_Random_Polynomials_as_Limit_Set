import KacSecondMomentLimitSet.GeometricBlockScales
import KacSecondMomentLimitSet.MaskedBlockPolynomials
import KacSecondMomentLimitSet.SignedPolynomialDifferences

set_option autoImplicit false

open Polynomial Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem signed_polynomial_difference_eq_geometric_block_field
    {m₀ : ℕ} (hm₀ : 0 < m₀) (N K : ℕ) (β : ℝ) (a b : ℕ → ℝ)
    (hEnd : N + 1 ≤ growingBlockStart (geometricBlockLength m₀) K) (z : ℂ) :
    (∑ s ∈ geometricBlockLabels K, (Complex.cosh z)⁻¹ *
      (realShiftedBlockPolynomial
        (fun i => rowMask (signedCoefficientDifference β a b) N
          (growingBlockStart (geometricBlockLength m₀) (geometricBlockLabelIndex s) + i))
        (growingBlockStart (geometricBlockLength m₀) (geometricBlockLabelIndex s))
        (geometricBlockLength m₀ (geometricBlockLabelIndex s) - 1)).eval₂ Complex.ofRealHom (Complex.tanh z)) =
      (Complex.cosh z)⁻¹ * ((kacPolynomial a N).eval₂ Complex.ofRealHom ((β : ℂ) * Complex.tanh z) -
        (kacPolynomial b N).eval₂ Complex.ofRealHom ((β : ℂ) * Complex.tanh z)) := by
  let d := geometricBlockLength m₀
  let F (k : ℕ) := realShiftedBlockPolynomial
    (fun i => rowMask (signedCoefficientDifference β a b) N (growingBlockStart d k + i))
    (growingBlockStart d k) (d k - 1)
  have hBlocks : kacPolynomial (signedCoefficientDifference β a b) N = ∑ k ∈ range K, F k :=
    kacPolynomial_eq_masked_growing_blocks _ N K d (geometricBlockLength_pos hm₀) hEnd
  calc
    _ = ∑ k ∈ range K, (Complex.cosh z)⁻¹ * (F k).eval₂ Complex.ofRealHom (Complex.tanh z) :=
      sum_geometricBlockLabels K (fun k => (Complex.cosh z)⁻¹ * (F k).eval₂ Complex.ofRealHom (Complex.tanh z))
    _ = (Complex.cosh z)⁻¹ * (∑ k ∈ range K, F k).eval₂ Complex.ofRealHom (Complex.tanh z) := by
      rw [Polynomial.eval₂_finset_sum, Finset.mul_sum]
    _ = _ := by rw [← hBlocks, signedCoefficientDifference_eval₂]

end KacSecondMomentLimitSet
