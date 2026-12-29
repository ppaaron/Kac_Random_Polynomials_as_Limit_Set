import KacFiniteMomentLimitSet.FilteredRolleKernelBound
import KacFiniteMomentLimitSet.ConditionalCoefficientSplit
import KacFiniteMomentLimitSet.FilteredHighCircleEnvelope
import KacFiniteMomentLimitSet.HighJetRemainderTolerance

set_option autoImplicit false

open Finset Set Complex KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1800000 in
theorem filtered_root_witness_small_jet_or_high_envelope
    (E F J : Finset ℕ) (n h q₀ d : ℕ) {t : ℝ} (ht : 0 < t)
    (hh : 512 ≤ (h : ℝ)) (hE : E.card ≤ h) (hJ : J ⊆ Finset.range (n + 1))
    (α a m X : ℕ → ℝ)
    (hOrders : ∀ j : Fin d, q₀ + j.val ≤ h)
    (hScales : ∀ j : Fin d, 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t (q₀ + j.val))
    {z : Fin (2 * h) → ℝ} (hz : StrictMono z) (hI : ∀ i, z i ∈ Icc t (t + t / 1024))
    (hZero : ∀ i, kacLogCoordinateEval (fun k => α k * filledCenteredCoefficient J a m X k) n (z i) = 0)
    (hRemainder : ∀ (j : Fin d) (x : ℝ), x ∈ Icc t (t + t / 1024) →
      ‖(∑ i ∈ Finset.range (n + 1) \ J, (α i * m i : ℝ) • filteredHighDerivativeKernel E F t h (q₀ + j.val) i (x : ℂ)) +
        (∑ i ∈ J, (α i * a i : ℝ) • filteredHighDerivativeKernel E F t h (q₀ + j.val) i (x : ℂ))‖ ≤
          2 * Real.exp (-(h : ℝ) / 32)) :
    let b := fun (j : Fin d) (i : ℕ) =>
      (finiteExponentFilter E).eval (i : ℝ) * kacLogDerivativeWeight t (q₀ + j.val) i /
        filteredLogDerivativeScale (finiteExponentFilter E) F t (q₀ + j.val)
    (∀ j : Fin d,
      |linearCoefficientJet (maskedPhaseLinearWeight b α J) (Finset.range (n + 1)) X j -
        (-linearCoefficientJet b (Finset.range (n + 1))
          (fun i => α i * deterministicRevealedMeanCoefficient J a m i) j)| ≤ Real.exp (-(h : ℝ) / 256)) ∨
    ∃ j : Fin d, Real.exp (-(h : ℝ) / 128) ≤
      filteredHighCircleEnvelope (fun i (_ : Unit) => α i * X i) E F (Finset.range (n + 1) \ J) t h (q₀ + j.val) () := by
  classical
  dsimp only
  let D := Finset.range (n + 1)
  let ξ (i : ℕ) := α i * filledCenteredCoefficient J a m X i
  let b (j : Fin d) (i : ℕ) :=
    (finiteExponentFilter E).eval (i : ℝ) * kacLogDerivativeWeight t (q₀ + j.val) i /
      filteredLogDerivativeScale (finiteExponentFilter E) F t (q₀ + j.val)
  by_cases hBad : ∃ j : Fin d, Real.exp (-(h : ℝ) / 128) ≤
      filteredHighCircleEnvelope (fun i (_ : Unit) => α i * X i) E F (D \ J) t h (q₀ + j.val) ()
  · exact Or.inr hBad
  · apply Or.inl
    obtain ⟨u, hu, hUI, hUZero⟩ := exists_finite_filtered_log_root_witness_of_capacity (q := h) E ξ n hz hI hZero
      (show E.card + h ≤ 2 * h by omega)
    intro j
    have hEnvelope : filteredHighCircleEnvelope (fun i (_ : Unit) => α i * X i) E F (D \ J) t h (q₀ + j.val) () ≤
        Real.exp (-(h : ℝ) / 128) := (lt_of_not_ge (fun h => hBad ⟨j, h⟩)).le
    have hKernel (x : ℝ) (hx : x ∈ Icc t (t + t / 1024)) :
        ‖∑ i ∈ D, (ξ i : ℂ) * filteredHighDerivativeKernel E F t h (q₀ + j.val) i (x : ℂ)‖ ≤
          Real.exp (-(h : ℝ) / 128) + 2 * Real.exp (-(h : ℝ) / 32) := by
      have hFree := (filteredHighCircleEnvelope_dominates (fun i (_ : Unit) => α i * X i)
        E F (D \ J) ht h (q₀ + j.val) () (x : ℂ) (short_high_interval_in_half_circle ht hx)).trans hEnvelope
      rw [Finset.sum_coe_sort (D \ J) (fun i : ℕ => ((α i * X i : ℝ) : ℂ) *
        filteredHighDerivativeKernel E F t h (q₀ + j.val) i (x : ℂ))] at hFree
      have hSplit := sum_smul_filled_centered_decomposition D J hJ α a m X
        (fun i => filteredHighDerivativeKernel E F t h (q₀ + j.val) i (x : ℂ))
      simp only [Complex.real_smul] at hSplit
      change (∑ i ∈ D, (ξ i : ℂ) * filteredHighDerivativeKernel E F t h (q₀ + j.val) i (x : ℂ)) = _ at hSplit
      rw [hSplit, add_assoc]
      exact (norm_add_le _ _).trans (add_le_add hFree (hRemainder j x hx))
    have hLow := filtered_log_jet_le_high_kernel_of_ordered_roots ξ E F n h (q₀ + j.val) ht
      (hOrders j) (hScales j) hu hUI hUZero (by positivity) hKernel
    have hIdentity := linear_jet_filled_centered_decomposition b α J D a m X j
    have hEq : linearCoefficientJet (maskedPhaseLinearWeight b α J) D X j -
        (-linearCoefficientJet b D (fun i => α i * deterministicRevealedMeanCoefficient J a m i) j) =
        linearCoefficientJet b D ξ j := by
      rw [hIdentity]
      ring
    change |linearCoefficientJet (maskedPhaseLinearWeight b α J) D X j -
        (-linearCoefficientJet b D (fun i => α i * deterministicRevealedMeanCoefficient J a m i) j)| ≤ _
    rw [hEq]
    exact hLow.trans (high_jet_remainder_tolerance hh)

end KacFiniteMomentLimitSet
