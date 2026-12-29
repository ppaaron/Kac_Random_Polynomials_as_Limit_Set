import KacFiniteMomentLimitSet.CappedJointSmallJets
import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel

set_option autoImplicit false

open Finset

namespace KacFiniteMomentLimitSet

theorem shallowSelectedJetWeight_vanishes {E : Finset ℕ} {i : ℕ} (hi : i ∈ E)
    (η : ℝ) (h : ℕ) (t : ℝ) (j : Fin ⌊η * (h : ℝ)⌋₊) :
    shallowSelectedJetWeight η h t E j i = 0 := by
  simp only [shallowSelectedJetWeight, finiteExponentFilter_vanishes hi, zero_mul, zero_div]

theorem masked_shallow_jet_eliminated_holes
    (E J : Finset ℕ) (hJE : J ⊆ E) (η : ℝ) (h : ℕ) (t : ℝ) (α : ℕ → ℝ) :
    maskedPhaseLinearWeight (shallowSelectedJetWeight η h t E) α J =
      maskedPhaseLinearWeight (shallowSelectedJetWeight η h t E) α ∅ := by
  classical
  funext j i
  by_cases hi : i ∈ J
  · simp only [maskedPhaseLinearWeight, if_pos hi, Finset.notMem_empty, ite_false,
      shallowSelectedJetWeight_vanishes (hJE hi), zero_mul]
  · simp only [maskedPhaseLinearWeight, if_neg hi, Finset.notMem_empty, ite_false]

theorem filteredHighDerivativeKernel_vanishes {E : Finset ℕ} {i : ℕ} (hi : i ∈ E)
    (F : Finset ℕ) (t : ℝ) (h q : ℕ) (z : ℂ) :
    filteredHighDerivativeKernel E F t h q i z = 0 := by
  simp only [filteredHighDerivativeKernel, finiteExponentFilter_vanishes hi, zero_mul,
    Complex.ofReal_zero]

end KacFiniteMomentLimitSet
