import KacChapterSeven.GapJets
import KacLimitSet2611.GaussianCoefficientTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem gapHorizon_bound {L : ℝ} (hL : 30 ≤ L) :
    ∀ᶠ n : ℕ in atTop, (gapHorizon L n:ℝ) ≤ Real.log n ∧ gapHorizon L n ≤ n := by
  filter_upwards [(gapHorizon_negligible hL).eventually (ge_mem_nhds zero_lt_one),
    eventually_gt_atTop 1] with n h hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have he := (div_le_one (Real.log_pos hn')).mp h
  exact ⟨he,Nat.cast_le (α:=ℝ) |>.mp (he.trans (Real.log_le_self (by linarith)))⟩

def coefficientMiss (n : ℕ) := {x : Path | ¬∀ j ≤ n, |x j| ≤ (n:ℝ)^10}

theorem coefficientMiss_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => x) ν) :
    ∀ᶠ n : ℕ in atTop, (iidCoefficientMeasure ν).real (coefficientMiss n) ≤ (n:ℝ)^(-6:ℝ) := by
  letI : IsProbabilityMeasure (iidCoefficientMeasure ν) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))
  let C := ∫ x : ℝ, |x| ∂ν
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    eventually_ge_atTop 2] with n hc hn
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  let E := {x : ℝ | (n:ℝ)^10 ≤ |x|}
  have he : (n:ℝ)^10 * ν.real E ≤ n :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      hν.abs _).trans hc
  have hf : coefficientMiss n ⊆ ⋃ j ∈ Finset.range (n+1), (Function.eval j) ⁻¹' E := by
    intro x hx
    by_contra hv
    exact hx (fun j hj => le_of_not_gt (fun hh' => hv
      (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hh'.le⟩)))
  refine (measureReal_mono (μ:=iidCoefficientMeasure ν) hf (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (ν.real E) (fun j _ =>
      preserved_bound (measurePreserving_eval_infinitePi (fun _ => ν) j) E)).trans ?_))
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one, Real.rpow_neg hp.le,
    Real.rpow_ofNat]
  have h₁ : (n:ℝ)+1 ≤ (n:ℝ)^3 := by
    nlinarith [show (4:ℝ) ≤ (n:ℝ)^2 by nlinarith,
      mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (n:ℝ)^2 by nlinarith) hp.le]
  refine (mul_le_mul_of_nonneg_right h₁ measureReal_nonneg).trans ?_
  have h₂ := (le_div_iff₀ (show 0 < (n:ℝ)^10 by positivity)).mpr
    (show ν.real E*(n:ℝ)^10 ≤ n by rwa [mul_comm])
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq
    (by field_simp)

def rawEnvelope (n : ℕ) := {g : Path | ∃ j : ℕ, (n:ℝ)^10*((j:ℝ)+1) < |g j|}

theorem rawEnvelope_tail :
    ∀ᶠ n : ℕ in atTop, gaussianCoefficientMeasure.real (rawEnvelope n) ≤ (n:ℝ)^(-6:ℝ) := by
  obtain ⟨C,hC,he⟩ := gaussianCoefficient_envelope_tail
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    eventually_ge_atTop 7] with n hc hn
  have hh : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have ho : (1:ℝ) ≤ n := by linarith
  have hle : 7 * Real.log n ≤ (n:ℝ)^10 :=
    (mul_le_mul hh (Real.log_le_self hp.le) (Real.log_natCast_nonneg _) hp.le).trans
      (by rw [←sq]; exact pow_le_pow_right₀ ho (by decide))
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (he _ (one_le_pow₀ ho (n:=10)))).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity),Real.rpow_def_of_pos hp]
  refine (mul_le_mul hc (Real.exp_le_exp.mpr (neg_le_neg hle)) (Real.exp_pos _).le hp.le).trans_eq ?_
  exact (congrArg (fun a => a * Real.exp (-(7 * Real.log n))) (Real.exp_log hp).symm).trans
    (by rw [←Real.exp_add]; congr 1; ring)

end KacChapterSeven
