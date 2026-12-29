import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Tilted

/-! The exponential tilt has mean equal to the log-MGF derivative.
Its relative entropy is the tilt times that mean minus the log-MGF. -/
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem exponentialTilt_cgf_mean_and_entropy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {s : ℝ} (hs : s∈interior (integrableExpSet Z μ)) :
    let Q := μ.tilted (fun ω => s*Z ω)
    IsProbabilityMeasure Q ∧ (∫ ω, Z ω ∂Q)=deriv (cgf Z μ) s ∧
      klDiv Q μ ≠ ⊤ ∧ (klDiv Q μ).toReal=s*deriv (cgf Z μ) s-cgf Z μ s := by
  let f (ω : Ω) := s*Z ω
  let Q := μ.tilted f
  have hI : Integrable (fun ω => Real.exp (f ω)) μ :=
    integrable_of_mem_integrableExpSet (interior_subset hs)
  letI hQ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hI
  have hprod := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hs 1
  have hZ : Integrable Z Q := by
    apply (integrable_tilted_iff hI Z).mpr
    simpa only [f,smul_eq_mul,mul_comm,pow_one] using hprod
  have hmean : (∫ ω, Z ω ∂Q)=deriv (cgf Z μ) s := by
    rw [integral_tilted f,deriv_cgf hs]
    change (∫ ω, (Real.exp (f ω) / mgf Z μ s) * Z ω ∂μ) =
        (∫ ω, Z ω * Real.exp (f ω) ∂μ) / mgf Z μ s
    rw [←integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ω => by ring)
  have hAC : Q ≪ μ := tilted_absolutelyContinuous μ f
  have hEq : (llr Q μ)=ᵐ[Q] (fun ω => f ω-cgf Z μ s) :=
    hAC.ae_le (log_rnDeriv_tilted_left_self hI)
  have hLLR : Integrable (llr Q μ) Q := by
    rw [integrable_congr hEq]
    exact (hZ.const_mul s).sub (integrable_const _)
  refine ⟨hQ,hmean,klDiv_ne_top hAC hLLR,?_⟩
  rw [toReal_klDiv_of_measure_eq hAC (by simp),integral_congr_ae hEq]
  change (∫ ω, s*Z ω-cgf Z μ s ∂Q)=_
  rw [integral_sub (hZ.const_mul s) (integrable_const _),integral_const_mul,hmean]
  simp

end KacLimitSet2611
