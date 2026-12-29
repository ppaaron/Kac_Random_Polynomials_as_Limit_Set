import KacFiniteMomentLimitSet.AdmissibleRevealedRemainder

set_option autoImplicit false

open Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def highKernelRemainderEnvelope (L : ℝ) (J : Finset ℕ) (t h : ℝ) : ℝ :=
  (2 * L * (h + 1)) * ∑ i ∈ J,
    Real.exp (-(h / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|))

theorem highKernelRemainderEnvelope_nonnegative {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (J : Finset ℕ) (t : ℝ) : 0 ≤ highKernelRemainderEnvelope L J t h := by
  unfold highKernelRemainderEnvelope
  positivity

theorem unremoved_high_kernel_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ℕ) (a ℓ : ℕ → ℝ) (V : ℕ → E) {L h t : ℝ}
    (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hAmp : ∀ i ∈ J, |a i| ≤ L * Real.sqrt ((i : ℝ) + 1) * Real.exp (ℓ i))
    (hKernel : ∀ i ∈ J, Real.sqrt ((i : ℝ) + 1) * ‖V i‖ ≤
      (2 * (h + 1)) * Real.exp (-(h / 4) * (1 + |Real.log (t * ((i : ℝ) + 1) / h)|))) :
    ‖∑ i ∈ J \ localHighKernelFilter J ℓ t h, a i • V i‖ ≤ highKernelRemainderEnvelope L J t h := by
  classical
  let F := localHighKernelFilter J ℓ t h
  let D (i : ℕ) := 1 + |Real.log (t * ((i : ℝ) + 1) / h)|
  have hC : 0 ≤ 2 * L * (h + 1) := by positivity
  have hTerm (i : ℕ) (hi : i ∈ J \ F) :
      ‖a i • V i‖ ≤ (2 * L * (h + 1)) * Real.exp (-(h / 8) * D i) := by
    have hiJ := (Finset.mem_sdiff.mp hi).1
    have hℓ : ℓ i ≤ (h / 8) * D i := localHighKernelFilter_unremoved J ℓ t h hi
    calc
      _ = |a i| * ‖V i‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (L * Real.sqrt ((i : ℝ) + 1) * Real.exp (ℓ i)) * ‖V i‖ :=
        mul_le_mul_of_nonneg_right (hAmp i hiJ) (norm_nonneg _)
      _ = (L * Real.exp (ℓ i)) * (Real.sqrt ((i : ℝ) + 1) * ‖V i‖) := by ring
      _ ≤ (L * Real.exp (ℓ i)) * ((2 * (h + 1)) * Real.exp (-(h / 4) * D i)) :=
        mul_le_mul_of_nonneg_left (hKernel i hiJ) (mul_nonneg hL (Real.exp_pos _).le)
      _ = (2 * L * (h + 1)) * (Real.exp (ℓ i) * Real.exp (-(h / 4) * D i)) := by ring
      _ = (2 * L * (h + 1)) * Real.exp (ℓ i + (-(h / 4) * D i)) :=
        congrArg (fun z : ℝ => (2 * L * (h + 1)) * z) (Real.exp_add _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hℓ])) hC
  calc
    _ ≤ ∑ i ∈ J \ F, ‖a i • V i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ J \ F, (2 * L * (h + 1)) * Real.exp (-(h / 8) * D i) := Finset.sum_le_sum hTerm
    _ ≤ ∑ i ∈ J, (2 * L * (h + 1)) * Real.exp (-(h / 8) * D i) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i _hi _hnot => mul_nonneg hC (Real.exp_pos _).le)
    _ = _ := (Finset.mul_sum _ _ _).symm

end KacSecondMomentLimitSet
