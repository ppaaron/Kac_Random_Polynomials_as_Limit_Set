import KacLimitSet2611.PathDerivativeObservables
import KacLimitSet2611.KacSechCompactDerivatives
import KacLimitSet2611.GaussianStationaryCounts
import KacLimitSet2611.GaussianZeroSeriesBridge
import KacLimitSet2611.GaussianCoefficientTail

/-! Stationarity of the path law gives one uniform derivative envelope
for every translated unit interval. -/
open Set MeasureTheory Filter

namespace KacLimitSet2611

private theorem deriv_translate_real_arg {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a : ℝ) :
    deriv (fun t => f (t+a)) = fun t => deriv f (t+a) := by
  funext t
  have h := ((hf (t+a)).hasDerivAt.comp t ((hasDerivAt_id t).add_const a)).deriv
  simpa only [Function.comp_apply,id_eq,mul_one] using h

private theorem contDiff_gaussian_regular_path (ω : ℕ → ℝ) :
    ContDiff ℝ 3 (fun u => gaussianRegularProcess u ω) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  exact (gaussianRegularProcess_analytic ω u (mem_univ u)).contDiffAt

def gaussianUnitDerivativeBad (a B : ℝ) : Set (ℕ → ℝ) :=
  {ω | ∃ t ∈ Icc a (a+1), B < |deriv (fun u => gaussianRegularProcess u ω) t| ∨
    B < |deriv (deriv (fun u => gaussianRegularProcess u ω)) t|}

private theorem gaussianUnitDerivativeBad_eq_path_preimage (a B : ℝ) :
    gaussianUnitDerivativeBad a B =
      (fun ω t => gaussianRegularProcess (t+a) ω) ⁻¹' pathUnitDerivativesBad B := by
  ext ω
  let f (t : ℝ) := gaussianRegularProcess t ω
  have hf : ContDiff ℝ 3 f := contDiff_gaussian_regular_path ω
  have hf' := hf.deriv' (n:=2)
  have hct : ContDiff ℝ 3 (fun t => f (t+a)) := hf.comp (by fun_prop)
  change (∃ t∈Icc a (a+1), B < |deriv f t| ∨ B < |deriv (deriv f) t|) ↔
    (fun t => f (t+a)) ∈ pathUnitDerivativesBad B
  rw [pathUnitDerivativesBad_iff hct, deriv_translate_real_arg (hf.differentiable (by norm_num)) a,
    deriv_translate_real_arg (hf'.differentiable (by norm_num)) a]
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨t-a,⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩,?_⟩
    simpa only [sub_add_cancel] using h
  · rintro ⟨t,ht,h⟩
    exact ⟨t+a,⟨by linarith only [ht.1],by linarith only [ht.2]⟩,h⟩

theorem measurableSet_gaussianUnitDerivativeBad (a B : ℝ) :
    MeasurableSet (gaussianUnitDerivativeBad a B) := by
  rw [gaussianUnitDerivativeBad_eq_path_preimage]
  exact (measurableSet_pathUnitDerivativesBad _).preimage
    (measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess (t+a)))

theorem gaussianUnitDerivativeBad_measureReal_eq_at_zero (a B : ℝ) :
    gaussianCoefficientMeasure.real (gaussianUnitDerivativeBad a B) =
      gaussianCoefficientMeasure.real (gaussianUnitDerivativeBad 0 B) := by
  rw [gaussianUnitDerivativeBad_eq_path_preimage,gaussianUnitDerivativeBad_eq_path_preimage]
  simp only [add_zero,measureReal_def]
  have hA : Measurable (fun (ω : ℕ → ℝ) t => gaussianRegularProcess (t+a) ω) :=
    measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess (t+a))
  have h₀ : Measurable (fun (ω : ℕ → ℝ) t => gaussianRegularProcess t ω) :=
    measurable_pi_lambda _ measurable_gaussianRegularProcess
  rw [←Measure.map_apply hA (measurableSet_pathUnitDerivativesBad B),
    ←Measure.map_apply h₀ (measurableSet_pathUnitDerivativesBad B),gaussianRegularProcess_map_translate]

theorem exists_gaussianUnitDerivativeBad_measureReal_le :
    ∃ C ≥ (0:ℝ), ∃ B > (0:ℝ), ∀ A : ℝ, 1≤A → ∀ a : ℝ,
      gaussianCoefficientMeasure.real (gaussianUnitDerivativeBad a (B*A)) ≤
        C*Real.exp (-A) := by
  obtain ⟨C,hC,htail⟩ := gaussianCoefficient_envelope_tail
  obtain ⟨B,hB,hder⟩ := exists_kacSechPowerSeries_unit_derivative_bound
  refine ⟨C,hC,B,hB,?_⟩
  intro A hA a
  rw [gaussianUnitDerivativeBad_measureReal_eq_at_zero]
  let env : Set (ℕ → ℝ) := {ω | ∃ j : ℕ, A*((j:ℝ)+1) < |ω j|}
  have hsub : gaussianUnitDerivativeBad 0 (B*A) ≤ᵐ[gaussianCoefficientMeasure] env := by
    filter_upwards [gaussianRegularProcess_powerSeries_ae] with ω hω hb
    by_contra hE
    have he : (fun t => gaussianRegularProcess t ω)=kacSechPowerSeries ω :=
      funext (fun t => hω t)
    obtain ⟨t,ht,h⟩ := hb
    have ht' : |t|≤1 := by rw [abs_of_nonneg ht.1]; simpa only [zero_add] using ht.2
    have hd := hder ω A (zero_le_one.trans hA) (fun j => not_lt.mp (fun h => hE ⟨j,h⟩)) t ht'
    rcases h with h | h
    · rw [he] at h
      exact (not_lt_of_ge hd.1) h
    · rw [he] at h
      exact (not_lt_of_ge hd.2) h
  change (gaussianCoefficientMeasure (gaussianUnitDerivativeBad 0 (B*A))).toReal≤_
  refine (ENNReal.toReal_mono (measure_ne_top _ env) (measure_mono_ae hsub)).trans ?_
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail A hA)
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le)] using h

end KacLimitSet2611

