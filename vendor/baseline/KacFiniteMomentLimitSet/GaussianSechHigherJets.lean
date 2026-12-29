import KacFiniteMomentLimitSet.GaussianSechSmooth
import KacFiniteMomentLimitSet.GaussianClosedSpan
import KacFiniteMomentLimitSet.GaussianSpectralMoments

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace KacFiniteMomentLimitSet

noncomputable def gaussianSechHigherJetL2 (n : ℕ) (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  iteratedDeriv n gaussianSechL2 u

theorem gaussianSechHigherJetL2_contDiffOn (n : ℕ) :
    ContDiffOn ℝ ∞ (gaussianSechHigherJetL2 n) (Ioi 0) := by
  induction n with
  | zero => exact gaussianSechL2_contDiffOn
  | succ n ih =>
    change ContDiffOn ℝ ∞ (iteratedDeriv (n + 1) gaussianSechL2) (Ioi 0)
    rw [iteratedDeriv_succ]
    exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp ih).2

theorem hasDerivAt_gaussianSechHigherJetL2 (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gaussianSechHigherJetL2 n) (gaussianSechHigherJetL2 (n + 1) u) u := by
  have hOne : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hNe : (∞ : WithTop ℕ∞) ≠ 0 := ne_of_gt ((by norm_num : (0 : WithTop ℕ∞) < 1).trans_le hOne)
  have hDiff := ((gaussianSechHigherJetL2_contDiffOn n).differentiableOn hNe).differentiableAt (isOpen_Ioi.mem_nhds hu)
  simpa only [gaussianSechHigherJetL2, iteratedDeriv_succ] using hDiff.hasDerivAt

theorem gaussianSechHigherJetL2_finiteJoint {ι : Type*} [Fintype ι] (n : ι → ℕ) (u : ι → ℝ) :
    HasGaussianLaw (fun sample i => gaussianSechHigherJetL2 (n i) (u i) sample) gaussianCoefficientMeasure :=
  gaussianSechL2_iteratedDeriv_finiteJoint n u

theorem gaussianSechHigherJetL2_mean (n : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫ sample, gaussianSechHigherJetL2 n u sample ∂gaussianCoefficientMeasure) = 0 := by
  induction n generalizing u with
  | zero => exact gaussianSechProcess_mean u
  | succ n ih =>
    let one : Lp ℝ 2 gaussianCoefficientMeasure := (memLp_const (1 : ℝ)).toLp (fun _ : ℕ → ℝ => 1)
    have h := (hasDerivAt_const u one).inner ℝ (hasDerivAt_gaussianSechHigherJetL2 n hu)
    simp only [inner_zero_left, inner_zero_right, zero_add, add_zero] at h
    have hMean : HasDerivAt (fun t => ∫ sample, gaussianSechHigherJetL2 n t sample ∂gaussianCoefficientMeasure)
        (∫ sample, gaussianSechHigherJetL2 (n + 1) u sample ∂gaussianCoefficientMeasure) u := by
      dsimp only [one] at h
      simpa only [← l2_integral_eq_inner_one] using h
    have hEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 u]
        (fun t => ∫ sample, gaussianSechHigherJetL2 n t sample ∂gaussianCoefficientMeasure) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      exact (ih ht).symm
    exact (hMean.congr_of_eventuallyEq hEq).unique (hasDerivAt_const u 0)

set_option backward.isDefEq.respectTransparency false in
theorem gaussianSechHigherJetL2_value_inner_spectral (p : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (⟪gaussianSechHigherJetL2 p u, gaussianSechL2 v⟫ : ℂ) = gaussianSpectralJet p (u - v) := by
  induction p generalizing u v with
  | zero =>
    change (⟪gaussianSechL2 u, gaussianSechL2 v⟫ : ℂ) = _
    rw [gaussianSechL2_inner]
    simpa only [gaussianSpectralJet, gaussianSpectralJetIntegrand, pow_zero, one_mul] using (gaussianSpectralFourier_eq_sech (u - v)).symm
  | succ p ih =>
    have h := (hasDerivAt_gaussianSechHigherJetL2 p hu).inner ℝ (hasDerivAt_const u (gaussianSechL2 v))
    simp only [inner_zero_right, inner_zero_left, add_zero, zero_add] at h
    have hEq : (fun t : ℝ => gaussianSpectralJet p (t - v)) =ᶠ[𝓝 u]
        (fun t => (⟪gaussianSechHigherJetL2 p t, gaussianSechL2 v⟫ : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      exact (ih ht hv).symm
    have hSpec : HasDerivAt (fun t : ℝ => gaussianSpectralJet p (t - v)) (gaussianSpectralJet (p + 1) (u - v)) u := by
      simpa only [Function.comp_apply, id_eq, one_smul] using
        (hasDerivAt_gaussianSpectralJet p (u - v)).scomp u ((hasDerivAt_id u).sub_const v)
    exact ((h.ofReal_comp).congr_of_eventuallyEq hEq).unique hSpec

set_option backward.isDefEq.respectTransparency false in
theorem gaussianSechHigherJetL2_inner_spectral (p q : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (⟪gaussianSechHigherJetL2 p u, gaussianSechHigherJetL2 q v⟫ : ℂ) =
      (-1 : ℂ) ^ q * gaussianSpectralJet (p + q) (u - v) := by
  induction q generalizing p u v with
  | zero => simpa only [pow_zero, one_mul, Nat.add_zero] using gaussianSechHigherJetL2_value_inner_spectral p hu hv
  | succ q ih =>
    have h := (hasDerivAt_const v (gaussianSechHigherJetL2 p u)).inner ℝ (hasDerivAt_gaussianSechHigherJetL2 q hv)
    simp only [inner_zero_left, inner_zero_right, zero_add, add_zero] at h
    have hEq : (fun t : ℝ => (-1 : ℂ) ^ q * gaussianSpectralJet (p + q) (u - t)) =ᶠ[𝓝 v]
        (fun t => (⟪gaussianSechHigherJetL2 p u, gaussianSechHigherJetL2 q t⟫ : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
      exact (ih p hu ht).symm
    have hSpec : HasDerivAt (fun t : ℝ => (-1 : ℂ) ^ q * gaussianSpectralJet (p + q) (u - t))
        ((-1 : ℂ) ^ (q + 1) * gaussianSpectralJet (p + (q + 1)) (u - v)) v := by
      have hComp := (hasDerivAt_gaussianSpectralJet (p + q) (u - v)).scomp v
        ((hasDerivAt_const v u).sub (hasDerivAt_id v))
      convert hComp.const_mul ((-1 : ℂ) ^ q) using 1 <;>
        simp only [Function.comp_apply, id_eq, zero_sub, one_smul, neg_smul, pow_succ, Nat.add_assoc, mul_neg_one] <;> ring
    exact ((h.ofReal_comp).congr_of_eventuallyEq hEq).unique hSpec

end KacFiniteMomentLimitSet
