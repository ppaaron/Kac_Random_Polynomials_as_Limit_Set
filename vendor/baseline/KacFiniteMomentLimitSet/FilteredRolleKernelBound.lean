import KacFiniteMomentLimitSet.FilteredHighKernelDerivative
import KacFiniteMomentLimitSet.FiniteFilterRootWitness

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem filtered_log_jet_le_high_kernel_of_ordered_roots
    (ξ : ℕ → ℝ) (E F : Finset ℕ) (n h q : ℕ) {t V : ℝ} (ht : 0 < t) (hq : q ≤ h)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    {z : Fin h → ℝ} (hz : StrictMono z) (hI : ∀ i, z i ∈ Icc t (t + t / 1024))
    (hZero : ∀ i, kacLogCoordinateEval (fun j => (finiteExponentFilter E).eval (j : ℝ) * ξ j) n (z i) = 0)
    (hV : 0 ≤ V)
    (hKernel : ∀ x ∈ Icc t (t + t / 1024),
      ‖∑ i ∈ Finset.range (n + 1), (ξ i : ℂ) * filteredHighDerivativeKernel E F t h q i (x : ℂ)‖ ≤ V) :
    |∑ i ∈ Finset.range (n + 1),
      ((finiteExponentFilter E).eval (i : ℝ) * kacLogDerivativeWeight t q i /
        filteredLogDerivativeScale (finiteExponentFilter E) F t q) * ξ i| ≤ V := by
  classical
  let S := (Finset.univ : Finset (Fin h)).image z
  have hCard : S.card = h := by
    rw [Finset.card_image_of_injective _ hz.injective, Finset.card_univ, Fintype.card_fin]
  let C := shortLogDerivativeFactor t h q (filteredLogDerivativeScale (finiteExponentFilter E) F t q)
  have hC : 0 < C := shortLogDerivativeFactor_pos ht hS h q
  have hD (x : ℝ) (hx : x ∈ Icc t (t + t / 1024)) :
      |iteratedDeriv h (kacLogCoordinateEval (fun j => (finiteExponentFilter E).eval (j : ℝ) * ξ j) n) x| ≤ V / C := by
    have hk := hKernel x hx
    rw [filtered_high_kernel_sum_norm ξ E F n h q ht hS x] at hk
    exact (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using hk)
  have hRootsI (x : ℝ) (hx : x ∈ S) : x ∈ Icc t (t + t / 1024) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hI i
  have hRootsZero (x : ℝ) (hx : x ∈ S) :
      kacLogCoordinateEval (fun j => (finiteExponentFilter E).eval (j : ℝ) * ξ j) n x = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hZero i
  have hRolle := abs_iteratedDeriv_kacLogCoordinateEval_le_of_roots (q := q)
    (fun j => (finiteExponentFilter E).eval (j : ℝ) * ξ j) n S (by linarith only [ht])
    hRootsI hRootsZero (by rw [hCard]; exact hq) (div_nonneg hV hC.le) (by simpa only [hCard] using hD)
  rw [hCard, show t + t / 1024 - t = t / 1024 by ring] at hRolle
  rw [abs_filtered_log_derivative_normalized_sum]
  refine (div_le_div_of_nonneg_right hRolle hS.le).trans_eq ?_
  have hPow : (t / 1024) ^ (h - q) ≠ 0 := pow_ne_zero _ (by positivity)
  have hFact : ((h - q).factorial : ℝ) ≠ 0 := by positivity
  dsimp only [C, shortLogDerivativeFactor]
  field_simp [hS.ne', hPow, hFact]
  <;> ring

end KacFiniteMomentLimitSet
