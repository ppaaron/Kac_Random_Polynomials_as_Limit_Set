import KacLimitSet2611.GaussianGridFredholmCoeff
import KacLimitSet2611.WienerHopfFredholmBridge

/-! The scalar determinant on the uniform Gaussian grid has the actual
Wiener–Hopf Fredholm series as its limit. -/

open MeasureTheory Matrix Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem gaussianGridFredholmCoeff_eq_zero_of_large (L : ℝ) {m k : ℕ} (hk : m+1 < k) :
    gaussianGridFredholmCoeff L m k = 0 := by
  have hz (p : Fin k → Fin (m+1)) :
      ((gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).submatrix p p).det = 0 := by
    have hp : ¬ Function.Injective p := Fintype.not_injective_of_card_lt p (by simpa using hk)
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hp
    apply Matrix.det_zero_of_row_eq hne
    funext l
    simp only [submatrix_apply, hij]
  simp only [gaussianGridFredholmCoeff, hz, Finset.sum_const_zero, zero_div]

theorem gaussianGrid_scalar_det_eq_series (L q : ℝ) (m : ℕ) :
    (1+q • gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).det =
      ∑' k, q^k*gaussianGridFredholmCoeff L m k := by
  rw [det_one_add_smul_ordered_expansion, tsum_eq_sum (s := Finset.range (m+2))]
  · rfl
  · intro k hk
    have h : m+1 < k := by simp only [Finset.mem_range] at hk; omega
    rw [gaussianGridFredholmCoeff_eq_zero_of_large L h, mul_zero]

theorem tendsto_gaussianGrid_scalar_det {L : ℝ} (hL : 0 < L) (q : ℝ) :
    Tendsto (fun m => (1+q • gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).det)
      atTop (𝓝 (whFredholmKernelSeries L q)) := by
  simp_rw [gaussianGrid_scalar_det_eq_series, whFredholmKernelSeries]
  let C := |q| * (L/Real.pi)
  apply tendsto_tsum_of_dominated_convergence (summable_hadamard_entry_bound C (by
    apply mul_nonneg (abs_nonneg _)
    positivity))
  · intro k
    exact (tendsto_gaussianGridFredholmCoeff hL k).const_mul _
  · apply Eventually.of_forall
    intro m k
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      _ ≤ |q| ^ k * ((Real.sqrt k*(L/Real.pi))^k/(k.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left (gaussianGridFredholmCoeff_abs_le hL m k) (pow_nonneg (abs_nonneg _) _)
      _ = _ := by
        rw [← mul_div_assoc, ← mul_pow]
        congr 2
        dsimp only [C]
        ring

end KacLimitSet2611
