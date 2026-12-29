import KacFiniteMomentLimitSet.GeometricMomentForm

set_option autoImplicit false

open Set Metric Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem geometricMomentForm_euclidean_continuous (N : ℕ) :
    Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin N) => geometricMomentForm N x.1 (fun i => x.2 i)) := by
  have hMap : Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin N) => (x.1, fun i => x.2 i)) :=
    continuous_fst.prodMk (continuous_pi (fun i => (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp continuous_snd))
  exact (geometricMomentForm_continuous N).comp hMap

theorem geometricMomentForm_unit_bounds (N : ℕ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : τ₀ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ ∈ Icc 0 τ₀, ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 →
      c ≤ geometricMomentForm N τ (fun i => v i) ∧ geometricMomentForm N τ (fun i => v i) ≤ C := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin N)) := Icc 0 τ₀ ×ˢ sphere 0 1
  have hCompact : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  have hContinuous : ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin N) => geometricMomentForm N x.1 (fun i => x.2 i)) K :=
    (geometricMomentForm_euclidean_continuous N).continuousOn
  have hPositive : ∀ x ∈ K, 0 < geometricMomentForm N x.1 (fun i => x.2 i) := by
    intro x hx
    have hUnit : ‖x.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx.2
    have hv : (fun i => x.2 i) ≠ 0 := by
      intro h
      have hZero : x.2 = 0 := by ext i; exact congrFun h i
      rw [hZero, norm_zero] at hUnit
      norm_num at hUnit
    exact geometricMomentForm_strict_positive N hx.1.1 (hx.1.2.trans_lt hτ₁) _ hv
  obtain ⟨c, hc, hLower⟩ := hCompact.exists_forall_le' hContinuous hPositive
  obtain ⟨C, hUpper⟩ := hCompact.bddAbove_image hContinuous
  refine ⟨c, max C 1, hc, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro τ hτ v hv
  have hMem : (τ, v) ∈ K := ⟨hτ, by simpa only [mem_sphere, dist_zero_right] using hv⟩
  exact ⟨hLower _ hMem, (hUpper ⟨(τ, v), hMem, rfl⟩).trans (le_max_left _ _)⟩

theorem geometricMomentForm_uniform_bounds (N : ℕ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : τ₀ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ ∈ Icc 0 τ₀, ∀ v : EuclideanSpace ℝ (Fin N),
      c * (∑ i : Fin N, v i ^ 2) ≤ geometricMomentForm N τ (fun i => v i) ∧
      geometricMomentForm N τ (fun i => v i) ≤ C * (∑ i : Fin N, v i ^ 2) := by
  obtain ⟨c, C, hc, hC, hUnit⟩ := geometricMomentForm_unit_bounds N hτ₀ hτ₁
  refine ⟨c, C, hc, hC, ?_⟩
  intro τ hτ v
  by_cases hv : v = 0
  · subst v
    simp only [PiLp.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sum_const_zero, mul_zero,
      geometricMomentForm, zero_mul, sum_const_zero, le_refl, and_self]
  · have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : EuclideanSpace ℝ (Fin N) := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNorm), inv_mul_cancel₀ hNorm.ne']
    have hBack : (fun i => v i) = (fun i => ‖v‖ * w i) := by
      funext i
      dsimp only [w, PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hNorm.ne', one_mul]
    have hForm : geometricMomentForm N τ (fun i => v i) = ‖v‖ ^ 2 * geometricMomentForm N τ (fun i => w i) := by
      conv_lhs => rw [hBack]
      exact geometricMomentForm_homogeneous N τ ‖v‖ (fun i => w i)
    have hBounds := hUnit τ hτ w hw
    have hLower := mul_le_mul_of_nonneg_left hBounds.1 (sq_nonneg ‖v‖)
    have hUpper := mul_le_mul_of_nonneg_left hBounds.2 (sq_nonneg ‖v‖)
    rw [← hForm] at hLower hUpper
    rw [EuclideanSpace.real_norm_sq_eq] at hLower hUpper
    exact ⟨by simpa only [mul_comm] using hLower, by simpa only [mul_comm] using hUpper⟩

end KacFiniteMomentLimitSet
