import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem filteredHighDerivativeKernel_zero_on_filter (E F : Finset ℕ) (t : ℝ) (h q : ℕ)
    {i : ℕ} (hi : i ∈ E) (z : ℂ) : filteredHighDerivativeKernel E F t h q i z = 0 := by
  simp only [filteredHighDerivativeKernel, finiteExponentFilter_vanishes hi, zero_mul, Complex.ofReal_zero]

theorem filtered_high_kernel_sum_remove_filter (E F J : Finset ℕ) (t : ℝ) (h q : ℕ)
    (a : ℕ → ℝ) (z : ℂ) :
    (∑ i ∈ J, a i • filteredHighDerivativeKernel E F t h q i z) =
      ∑ i ∈ J \ E, a i • filteredHighDerivativeKernel E F t h q i z := by
  classical
  symm
  apply Finset.sum_subset Finset.sdiff_subset
  intro i hiJ hiNot
  have hiE : i ∈ E := by
    by_contra hne
    exact hiNot (Finset.mem_sdiff.mpr ⟨hiJ, hne⟩)
  simp only [filteredHighDerivativeKernel_zero_on_filter E F t h q hiE, Complex.real_smul, mul_zero]

end KacFiniteMomentLimitSet
