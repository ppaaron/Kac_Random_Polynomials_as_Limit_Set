import Mathlib

set_option autoImplicit false

open Polynomial Finset Set Metric
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def spectralAliasNode (x : ℝ) (l : ℕ) : ℂ :=
  Complex.I * ((x + 2 * Real.pi * (l : ℝ) : ℝ) : ℂ)

noncomputable def spectralAliasValue (k : ℕ) (x : ℝ) (v : Fin (k + 1) → ℂ) (l : Fin (k + 1)) : ℂ :=
  ∑ q : Fin (k + 1), v q * spectralAliasNode x l.val ^ q.val

noncomputable def spectralAliasEnergy (k : ℕ) (x : ℝ) (v : Fin (k + 1) → ℂ) : ℝ :=
  ∑ l : Fin (k + 1), ‖spectralAliasValue k x v l‖ ^ 2

theorem spectralAliasNode_injective (k : ℕ) (x : ℝ) :
    Function.Injective (fun l : Fin (k + 1) => spectralAliasNode x l.val) := by
  intro i j h
  unfold spectralAliasNode at h
  have h₁ := mul_left_cancel₀ Complex.I_ne_zero h
  have h₂ := Complex.ofReal_inj.mp h₁
  have h₃ : (i.val : ℝ) = (j.val : ℝ) := by nlinarith only [h₂, Real.pi_pos]
  exact Fin.ext (by exact_mod_cast h₃)

theorem spectralAliasEnergy_positive (k : ℕ) (x : ℝ) (v : Fin (k + 1) → ℂ) (hv : v ≠ 0) :
    0 < spectralAliasEnergy k x v := by
  classical
  have hExists : ∃ l : Fin (k + 1), spectralAliasValue k x v l ≠ 0 := by
    by_contra! hAll
    have hP : ofFn (k + 1) v ≠ 0 := by
      intro h
      apply hv
      exact (injective_ofFn _).eq_iff.mp (by simpa only [map_zero] using h)
    apply hP
    have hValues (l : Fin (k + 1)) : (ofFn (k + 1) v).eval (spectralAliasNode x l.val) = 0 := by
      rw [ofFn_eq_sum_monomial]
      simp only [eval_finset_sum, eval_monomial]
      exact hAll l
    rw [Lagrange.eq_interpolate (spectralAliasNode_injective k x).injOn
      (show (ofFn (k + 1) v).degree < (univ : Finset (Fin (k + 1))).card by
        simpa only [card_univ, Fintype.card_fin] using ofFn_degree_lt v)]
    simp only [Lagrange.interpolate_apply, hValues, map_zero, zero_mul, sum_const_zero]
  obtain ⟨l, hl⟩ := hExists
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨l, mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hl)⟩

theorem spectralAliasEnergy_continuous (k : ℕ) :
    Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin (k + 1)) => spectralAliasEnergy k p.1 (fun q => p.2 q)) := by
  unfold spectralAliasEnergy spectralAliasValue spectralAliasNode
  apply continuous_finset_sum
  intro l _
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finset_sum
  intro q _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℂ) q).comp continuous_snd).mul (by fun_prop)

theorem spectralAliasEnergy_homogeneous (k : ℕ) (x : ℝ) (c : ℂ) (v : Fin (k + 1) → ℂ) :
    spectralAliasEnergy k x (fun q => c * v q) = ‖c‖ ^ 2 * spectralAliasEnergy k x v := by
  unfold spectralAliasEnergy spectralAliasValue
  have hPoint (l : Fin (k + 1)) : (∑ q : Fin (k + 1), c * v q * spectralAliasNode x l.val ^ q.val) =
      c * (∑ q : Fin (k + 1), v q * spectralAliasNode x l.val ^ q.val) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  simp_rw [hPoint, norm_mul, mul_pow]
  rw [mul_sum]

theorem spectralAliasEnergy_unit_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (-Real.pi) Real.pi, ∀ v : EuclideanSpace ℂ (Fin (k + 1)), ‖v‖ = 1 →
      c ≤ spectralAliasEnergy k x (fun q => v q) := by
  let K : Set (ℝ × EuclideanSpace ℂ (Fin (k + 1))) := Icc (-Real.pi) Real.pi ×ˢ sphere 0 1
  have hCompact : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  have hPositive : ∀ p ∈ K, 0 < spectralAliasEnergy k p.1 (fun q => p.2 q) := by
    intro p hp
    have hv : (fun q => p.2 q) ≠ 0 := by
      intro h
      have hZero : p.2 = 0 := by ext q; exact congrFun h q
      simpa [hZero, mem_sphere] using hp.2
    exact spectralAliasEnergy_positive k p.1 _ hv
  obtain ⟨c, hc, hLower⟩ := hCompact.exists_forall_le' (spectralAliasEnergy_continuous k).continuousOn hPositive
  refine ⟨c, hc, ?_⟩
  intro x hx v hv
  apply hLower (x, v)
  exact ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hv⟩

theorem spectralAliasEnergy_uniform_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (-Real.pi) Real.pi, ∀ v : EuclideanSpace ℂ (Fin (k + 1)),
      c * ‖v‖ ^ 2 ≤ spectralAliasEnergy k x (fun q => v q) := by
  obtain ⟨c, hc, hUnit⟩ := spectralAliasEnergy_unit_lower k
  refine ⟨c, hc, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : EuclideanSpace ℂ (Fin (k + 1)) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNorm), inv_mul_cancel₀ hNorm.ne']
  have hBack : (fun q => v q) = (fun q => (‖v‖ : ℂ) * w q) := by
    funext q
    dsimp only [w, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hNorm.ne', Complex.ofReal_one, one_mul]
  have hEnergy : spectralAliasEnergy k x (fun q => v q) = ‖v‖ ^ 2 * spectralAliasEnergy k x (fun q => w q) := by
    conv_lhs => rw [hBack]
    rw [spectralAliasEnergy_homogeneous, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNorm]
  have h := mul_le_mul_of_nonneg_left (hUnit x hx w hw) (sq_nonneg ‖v‖)
  rw [← hEnergy] at h
  nlinarith only [h]

end KacFiniteMomentLimitSet
