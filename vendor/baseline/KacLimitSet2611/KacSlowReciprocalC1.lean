import KacLimitSet2611.KacSlowMainErrorRate
import KacLimitSet2611.KacAffineSqrtPrefixC1
import KacLimitSet2611.KacMainWindowC1Comparison

/-! Transfer the reverse prefix error to normalized values and derivatives
on both signed main windows. -/
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem ae_kacReciprocalMainC1Approximation_of_slow_blocks
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hc : ∀ᵐ ω ∂μ, KacSlowReversePrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω))) :
    ∀ᵐ ω ∂μ, KacReciprocalMainC1Approximation (15/16) (27/32) (ξ ω) (g ω) := by
  have hTr := hg.quasiMeasurePreserving.ae (ae_gaussianDegreeProcess_signed_C1_truncation_le 1 0)
  have hInv : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)⁻¹ ≤ Real.exp (-kacMainWindowStart (27/32) n) := by
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
      eventually_ge_atTop (1:ℕ)] with n hn hp
    have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have h := Real.log_le_log hN (le_add_of_nonneg_right zero_le_one)
    rw [←Real.exp_log (show 0<(n:ℝ)+1 by positivity),←Real.exp_neg,Real.exp_le_exp]
    have he : (Real.log (n:ℝ))^(27/32:ℝ) ≤ Real.log (n:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (27/32:ℝ)≤1)
    unfold kacMainWindowStart
    linarith only [h,he]
  filter_upwards [hc,hTr] with ω hω hGω
  unfold KacReciprocalMainC1Approximation
  filter_upwards [hω,hGω,hInv,eventually_slowBlock_mainWindow_error_le] with n hp hTrn hInv hRate σ hσ t ht
  dsimp only
  let X := signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))
  let Y := signedKacCoefficients σ (reverseKacCoefficients n (gaussianForwardCoefficients (g ω)))
  let G := fun u => gaussianDegreeProcess (n:ℤ) (σ*u) (g ω)
  let δ := Real.exp (-kacMainWindowStart (27/32) n)
  have ht₀ : 0≤t := (Real.rpow_nonneg (Real.log_natCast_nonneg _) _).trans ht.1
  have h := kacSechEval_value_and_deriv_sub_le_of_affine_sqrt_prefix (ξ:=X) (g:=Y)
    (U:=kacSlowReverseAdditive n) (E:=kacSlowReverseRelative n) ht₀ (by unfold kacSlowReverseAdditive; positivity) (by unfold kacSlowReverseRelative; positivity)
    (fun k hk => by simpa only [X,Y,signedKacCoefficients,kacSignedPrefixDifference,mul_sub] using hp k hk σ hσ)
  have hmargin : 14*kacSlowReverseAdditive n*Real.exp (-t)+280*kacSlowReverseRelative n<δ :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.1))
      (by unfold kacSlowReverseAdditive; positivity)) _).trans_lt hRate
  have htG : |t|≤gaussianFiniteCoreEndpoint n+0 := by rw [abs_of_nonneg ht₀,add_zero]; exact ht.2
  have hg' := hTrn σ hσ t htG
  dsimp only at hg'
  rw [pow_one] at hg'
  have hv : |kacSechEval Y n t-G t|≤δ := by
    simpa only [Y,G,abs_sub_comm] using hg'.1.trans hInv
  have hd : |deriv (kacSechEval Y n) t-deriv G t|≤δ := by
    simpa only [Y,G,abs_sub_comm] using hg'.2.trans hInv
  exact ⟨(abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le (h.1.trans_lt hmargin) hv).trans_eq (by ring)),
    (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le (h.2.trans_lt hmargin) hd).trans_eq (by ring))⟩

end KacLimitSet2611

