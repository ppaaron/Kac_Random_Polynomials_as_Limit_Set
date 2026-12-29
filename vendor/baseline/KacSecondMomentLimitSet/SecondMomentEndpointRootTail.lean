import KacSecondMomentLimitSet.SecondMomentEndpointSmallBox
import KacSecondMomentLimitSet.EndpointPolynomialWitness

set_option autoImplicit false

open Polynomial MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def endpointEvaluationSmallBoxBound (r p : ℝ) (d m : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (1 / 2) *
    ((20 / (1 - Real.exp (-(1 / 4 : ℝ)))) *
      (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) /
        Real.sqrt (((m / (2 * d) : ℕ) : ℝ) * p)) ^ d

def endpointPrefixRootEvent (α : ℕ → ℝ) (n h : ℕ) (a b H : ℝ) : Set (ℕ → ℝ) :=
  {sample | (∀ k ≤ n + 1, |∑ j ∈ range k, α j * sample j| ≤ H) ∧
    h ≤ realRootCount (kacPolynomial (fun j => α j * sample j) n) (Icc a b)}

theorem endpointAnchorOffset_range {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (i : Fin d) :
    a ≤ endpointAnchorOffset d a i ∧ endpointAnchorOffset d a i ≤ a + 1 / 5 := by
  have hPrev : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hIndex : (i.val : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val ≤ d - 1 by omega)
  have hRatio : (i.val : ℝ) / (5 * ((d - 1 : ℕ) : ℝ)) ≤ 1 / 5 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * ((d - 1 : ℕ) : ℝ))).mpr
    linarith only [hIndex]
  have hNonneg : (0 : ℝ) ≤ (i.val : ℝ) / (5 * ((d - 1 : ℕ) : ℝ)) := by positivity
  dsimp only [endpointAnchorOffset]
  exact ⟨by linarith only [hNonneg], by linarith only [hRatio]⟩

theorem endpoint_ordinary_anchor_mem {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) (i : Fin d) :
    endpointPowerNode m (endpointAnchorOffset d (7 / 5)) i ∈ Icc (1 - 2 / m) (1 - 1 / m) := by
  have hOffset := endpointAnchorOffset_range hd (7 / 5) i
  have hLower := div_le_div_of_nonneg_right hOffset.1 hm.le
  have hUpper := div_le_div_of_nonneg_right hOffset.2 hm.le
  have hInv : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
  dsimp only [endpointPowerNode]
  simp only [div_eq_mul_inv] at hLower hUpper ⊢
  constructor <;> nlinarith only [hLower, hUpper, hInv]

theorem endpoint_terminal_anchor_mem {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) (i : Fin d) :
    endpointPowerNode m (endpointAnchorOffset d (2 / 5)) i ∈ Icc (1 - 1 / m) 1 := by
  have hOffset := endpointAnchorOffset_range hd (2 / 5) i
  have hLower := div_le_div_of_nonneg_right hOffset.1 hm.le
  have hUpper := div_le_div_of_nonneg_right hOffset.2 hm.le
  have hInv : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
  dsimp only [endpointPowerNode]
  simp only [div_eq_mul_inv] at hLower hUpper ⊢
  constructor <;> nlinarith only [hLower, hUpper, hInv]

set_option maxHeartbeats 4000000 in
theorem second_moment_endpoint_prefix_root_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1) :
    ∃ r p : ℝ, 0 < r ∧ 0 < p ∧ p < 1 ∧
      ∀ (d m n h : ℕ), 2 ≤ d → 4 * d ≤ m → m ≤ n + 1 →
        ∀ α : ℕ → ℝ, (∀ j, |α j| = 1) → ∀ H > 0,
          ((iidCoefficientMeasure ν).real (endpointPrefixRootEvent α n h (1 - 2 / (m : ℝ)) (1 - 1 / (m : ℝ)) H) ≤
            endpointEvaluationSmallBoxBound r p d m ((8 * H) * (2 / 3 : ℝ) ^ h)) ∧
          ((n : ℝ) ≤ 2 * m →
            (iidCoefficientMeasure ν).real (endpointPrefixRootEvent α n h (1 - 1 / (m : ℝ)) 1 H) ≤
              endpointEvaluationSmallBoxBound r p d m ((6 * Real.exp 1 * H) * (2 / 3 : ℝ) ^ h)) := by
  obtain ⟨r, p, hr, hp, hpOne, hSampling⟩ := second_moment_endpoint_evaluation_small_box hM hMean hSecond
  refine ⟨r, p, hr, hp, hpOne, ?_⟩
  intro d m n h hd hm hn α hα H hH
  have hmReal : (2 : ℝ) ≤ m := by
    have hh : 2 ≤ m := by omega
    exact_mod_cast hh
  have hmPos : 0 < (m : ℝ) := by linarith only [hmReal]
  constructor
  · have hBox := hSampling d m n hd hm hn (7 / 5) (by norm_num) le_rfl α hα
      ((8 * H) * (2 / 3 : ℝ) ^ h) (by positivity) (fun _ => 0)
    refine (measureReal_mono ?_).trans hBox
    intro sample hSample i
    have hPoint := ordinary_endpoint_roots_force_anchor_values (fun j => α j * sample j) n h hmReal hH.le hSample.1 hSample.2
      (endpointPowerNode (m : ℝ) (endpointAnchorOffset d (7 / 5)) i) (endpoint_ordinary_anchor_mem hd hmPos i)
    simpa only [sub_zero] using hPoint
  · intro hnUpper
    have hBox := hSampling d m n hd hm hn (2 / 5) (by norm_num) (by norm_num) α hα
      ((6 * Real.exp 1 * H) * (2 / 3 : ℝ) ^ h) (by positivity) (fun _ => 0)
    refine (measureReal_mono ?_).trans hBox
    intro sample hSample i
    have hPoint := terminal_endpoint_roots_force_anchor_values (fun j => α j * sample j) n h
      (show (1 : ℝ) ≤ m by linarith only [hmReal]) hH.le hnUpper hSample.1 hSample.2
      (endpointPowerNode (m : ℝ) (endpointAnchorOffset d (2 / 5)) i) (endpoint_terminal_anchor_mem hd hmPos i)
    simpa only [sub_zero] using hPoint

end KacSecondMomentLimitSet
