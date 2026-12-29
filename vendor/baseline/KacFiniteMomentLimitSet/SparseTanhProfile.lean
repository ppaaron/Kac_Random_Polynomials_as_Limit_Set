import KacFiniteMomentLimitSet.SparsePolynomial
import KacFiniteMomentLimitSet.SparseProfileEnvelope
import KacFiniteMomentLimitSet.SparseLogCoordinate
import KacLimitSet2611.GaussianPairIntensityDecay

set_option autoImplicit false

/-! The actual signed sparse drift sech(u) S(tanh u), including a uniform
length bound for every interval on which its magnitude stays intermediate. -/

open Polynomial Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def sparseTanhProfile {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (n : ι → ℕ) (u : ℝ) : ℝ :=
  (Real.cosh u)⁻¹ * (sparsePolynomial c n).eval (Real.tanh u)

theorem sparseTanhProfile_continuous {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (n : ι → ℕ) : Continuous (sparseTanhProfile c n) := by
  have hC : Continuous Real.cosh := continuous_iff_continuousAt.mpr
    (fun u => (Real.hasDerivAt_cosh u).continuousAt)
  have hT : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    (fun u => (KacLimitSet2611.hasDerivAt_tanh_reciprocal u).continuousAt)
  exact (hC.inv₀ (fun u => (Real.cosh_pos u).ne')).mul ((sparsePolynomial c n).continuous.comp hT)

theorem sparseTanhProfile_eq_exponential_profile {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ)
    {u : ℝ} (hu : 0 < u) :
    sparseTanhProfile c n u =
      sparseExponentialProfile c (fun i => (n i : ℝ)) (sparseLogCoordinate u) := by
  have ht : 0 < Real.tanh u := tanh_positive_of_positive hu
  have hExp : Real.exp (-2 * sparseLogCoordinate u) = (Real.tanh u) ^ 2 := by
    rw [show -2 * sparseLogCoordinate u = Real.log (Real.tanh u) + Real.log (Real.tanh u)
      by dsimp [sparseLogCoordinate]; ring, Real.exp_add, Real.exp_log ht, pow_two]
  have hSech : Real.sqrt (1 - Real.exp (-2 * sparseLogCoordinate u)) = (Real.cosh u)⁻¹ := by
    have h := KacLimitSet2611.tanh_sq_add_sech_sq u
    rw [hExp, show 1 - Real.tanh u ^ 2 = ((Real.cosh u)⁻¹) ^ 2 by linarith,
      Real.sqrt_sq (inv_nonneg.mpr (Real.cosh_pos u).le)]
  have hSum : exponentialSum c (fun i => (n i : ℝ)) (sparseLogCoordinate u) =
      (sparsePolynomial c n).eval (Real.tanh u) := by
    rw [sparsePolynomial_eval]
    unfold exponentialSum
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [show -(n i : ℝ) * sparseLogCoordinate u = (n i : ℝ) * Real.log (Real.tanh u)
      by dsimp [sparseLogCoordinate]; ring, Real.exp_nat_mul, Real.exp_log ht]
  rw [sparseExponentialProfile, hSech, hSum]
  rfl

theorem sparseTanhProfile_interval_width {k : ℕ} (hk : 0 < k)
    (c : Fin k → ℝ) (n : Fin k → ℕ)
    {u v r : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hr : 0 ≤ r)
    (hBand : ∀ z ∈ Icc u v,
      Real.exp (-r) ≤ |sparseTanhProfile c n z| ∧ |sparseTanhProfile c n z| ≤ Real.exp r) :
    v - u ≤ 128 * (k : ℝ) * (1 + r) := by
  have hv : 1 ≤ v := hu.trans huv
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have hOrder : sparseLogCoordinate v ≤ sparseLogCoordinate u := by
    rcases huv.eq_or_lt with h | h
    · rw [h]
    · exact (sparseLogCoordinate_strictAnti hu₀ hv₀ h).le
  have hXBand : ∀ x ∈ Icc (sparseLogCoordinate v) (sparseLogCoordinate u),
      Real.exp (-r) ≤ |sparseExponentialProfile c (fun i => (n i : ℝ)) x| ∧
        |sparseExponentialProfile c (fun i => (n i : ℝ)) x| ≤ Real.exp r := by
    intro x hx
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' huv (sparseLogCoordinate_continuousOn hu₀) hx
    have h := hBand z hz
    rwa [sparseTanhProfile_eq_exponential_profile c n (hu₀.trans_le hz.1), he] at h
  have hWidth := sparse_profile_logarithmic_width c (fun i => (n i : ℝ))
    (sparseLogCoordinate_pos hv₀) hOrder (sparseLogCoordinate_scale_bounds hu).2.2 hr hXBand
  have hLength := sparseLogCoordinate_length_comparison hu hv
  have hLog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h
    exact h
  have hK : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hA : 1 ≤ (k : ℝ) * (1 + r) := by nlinarith
  nlinarith only [hWidth, hLength, hLog4, hA]

end KacFiniteMomentLimitSet
