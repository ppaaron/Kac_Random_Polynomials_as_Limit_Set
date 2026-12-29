import KacFiniteMomentLimitSet.InterpolationRemainderBound
import KacFiniteMomentLimitSet.ComplexPowerJets

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def powerInterpolationConstant (k : ℕ) : ℝ :=
  2 * (1 + (6 * (k : ℝ) + 1) ^ k) * polynomialSamplingConstant k

theorem powerInterpolationConstant_nonneg (k : ℕ) : 0 ≤ powerInterpolationConstant k := by
  have h := polynomialSamplingConstant_nonneg k
  unfold powerInterpolationConstant
  positivity

set_option maxHeartbeats 1000000 in
theorem complex_power_interpolation_coefficients (S : Finset ℝ) {k : ℕ}
    (hS : ∀ r ∈ S, 0 < r ∧ r ≤ 1) (hCard : S.card ≤ k)
    {t : ℂ} (ht : (k : ℝ) ≤ t.re) (hNorm : ‖t‖ ≤ 5 * (k : ℝ)) :
    ∃ c : Fin k → ℂ, (∑ j, ‖c j‖) ≤ powerInterpolationConstant k ∧
      ∀ r ∈ S, (r : ℂ) ^ t = ∑ j, c j * (r : ℂ) ^ j.val := by
  classical
  by_cases hEmpty : S = ∅
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simpa only [norm_zero, sum_const_zero] using powerInterpolationConstant_nonneg k
    · intro r hr
      rw [hEmpty] at hr
      exact False.elim (notMem_empty r hr)
  have hNonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hk : 0 < k := hNonempty.card_pos.trans_le hCard
  let a := min (1 / 2 : ℝ) (S.min' hNonempty)
  have ha : 0 < a := lt_min (by norm_num) (hS _ (min'_mem S hNonempty)).1
  have haHalf : a ≤ 1 / 2 := min_le_left _ _
  have hSI : ∀ r ∈ S, r ∈ Set.Icc a 1 := by
    intro r hr
    exact ⟨(min_le_right _ _).trans (min'_le S r hr), (hS r hr).2⟩
  let PR : ℝ[X] := Lagrange.interpolate S id (fun r => (complexPowerJet t 0 r).re)
  let PI : ℝ[X] := Lagrange.interpolate S id (fun r => (complexPowerJet t 0 r).im)
  have hPR : PR.degree < S.card := Lagrange.degree_interpolate_lt _ Function.injective_id.injOn
  have hPI : PI.degree < S.card := Lagrange.degree_interpolate_lt _ Function.injective_id.injOn
  have hPRValues : ∀ r ∈ S, PR.eval r = (complexPowerJet t 0 r).re := by
    intro r hr
    exact Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hr
  have hPIValues : ∀ r ∈ S, PI.eval r = (complexPowerJet t 0 r).im := by
    intro r hr
    exact Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hr
  have hDRe : ∀ j < S.card, ∀ x ∈ Set.Icc a 1,
      HasDerivAt (fun u => (complexPowerJet t j u).re) (complexPowerJet t (j + 1) x).re x := by
    intro j hj x hx
    exact complexPowerJet_re_hasDerivAt ht (hj.trans_le hCard) (ha.trans_le hx.1)
  have hDIm : ∀ j < S.card, ∀ x ∈ Set.Icc a 1,
      HasDerivAt (fun u => (complexPowerJet t j u).im) (complexPowerJet t (j + 1) x).im x := by
    intro j hj x hx
    exact complexPowerJet_im_hasDerivAt ht (hj.trans_le hCard) (ha.trans_le hx.1)
  have hValue : ∀ x ∈ Set.Icc a 1, ‖complexPowerJet t 0 x‖ ≤ 1 := by
    intro x hx
    rw [complexPowerJet_zero, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1)]
    exact Real.rpow_le_one (ha.le.trans hx.1) hx.2 ((Nat.cast_nonneg k).trans ht)
  have hDerivative : ∀ x ∈ Set.Icc a 1, ‖complexPowerJet t S.card x‖ ≤ (6 * (k : ℝ) + 1) ^ k := by
    intro x hx
    exact (complexPowerJet_norm_bound ht hCard (ha.trans_le hx.1) hx.2).trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [hNorm]) k)
  have hB : 0 ≤ (6 * (k : ℝ) + 1) ^ k := by positivity
  have hRBound := interpolation_polynomial_coefficient_bound (fun j u => (complexPowerJet t j u).re) S PR
    ha.le haHalf hB hSI hCard hDRe hPR hPRValues
    (fun x hx => (Complex.abs_re_le_norm _).trans (hValue x hx))
    (fun x hx => (Complex.abs_re_le_norm _).trans (hDerivative x hx))
  have hIBound := interpolation_polynomial_coefficient_bound (fun j u => (complexPowerJet t j u).im) S PI
    ha.le haHalf hB hSI hCard hDIm hPI hPIValues
    (fun x hx => (Complex.abs_im_le_norm _).trans (hValue x hx))
    (fun x hx => (Complex.abs_im_le_norm _).trans (hDerivative x hx))
  let c (j : Fin k) : ℂ := (PR.coeff j.val : ℂ) + (PI.coeff j.val : ℂ) * Complex.I
  have hC (j : Fin k) : ‖c j‖ ≤ |PR.coeff j.val| + |PI.coeff j.val| :=
    (norm_add_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one])
  refine ⟨c, ?_, ?_⟩
  · calc
      _ ≤ ∑ j : Fin k, (|PR.coeff j.val| + |PI.coeff j.val|) := sum_le_sum (fun j _ => hC j)
      _ = (∑ j : Fin k, |PR.coeff j.val|) + (∑ j : Fin k, |PI.coeff j.val|) := sum_add_distrib
      _ ≤ powerInterpolationConstant k := by unfold powerInterpolationConstant; linarith only [hRBound, hIBound]
  · intro r hr
    have hPRk : PR.natDegree < k := by
      by_cases h : PR = 0
      · simpa only [h, natDegree_zero] using hk
      · exact (natDegree_lt_iff_degree_lt h).mpr (hPR.trans_le (by exact_mod_cast hCard))
    have hPIk : PI.natDegree < k := by
      by_cases h : PI = 0
      · simpa only [h, natDegree_zero] using hk
      · exact (natDegree_lt_iff_degree_lt h).mpr (hPI.trans_le (by exact_mod_cast hCard))
    have hSum (P : ℝ[X]) (hP : P.natDegree < k) :
        (∑ j : Fin k, (P.coeff j.val : ℂ) * (r : ℂ) ^ j.val) = ((P.eval r : ℝ) : ℂ) := by
      have hReal : (∑ j : Fin k, P.coeff j.val * r ^ j.val) = P.eval r := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => P.coeff j * r ^ j) k]
        exact (Polynomial.eval_eq_sum_range' hP r).symm
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] using congrArg Complex.ofReal hReal
    symm
    calc
      _ = (∑ j : Fin k, (PR.coeff j.val : ℂ) * (r : ℂ) ^ j.val) +
          (∑ j : Fin k, (PI.coeff j.val : ℂ) * (r : ℂ) ^ j.val) * Complex.I := by
        rw [sum_mul, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        dsimp only [c]
        ring
      _ = ((PR.eval r : ℝ) : ℂ) + ((PI.eval r : ℝ) : ℂ) * Complex.I := by rw [hSum PR hPRk, hSum PI hPIk]
      _ = (complexPowerJet t 0 r).re + (complexPowerJet t 0 r).im * Complex.I := by rw [hPRValues r hr, hPIValues r hr]
      _ = _ := by rw [Complex.re_add_im, complexPowerJet_zero]

end KacFiniteMomentLimitSet
