import KacChapterSeven.CloseSections
import KacFiniteMomentLimitSet.LocalAnalyticRealComparison
import KacLimitSet2611.KacReciprocalTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem eventually_positive_interior : ∀ᶠ K in atTop, 0 < interiorRadius K := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have ht := hlog.comp (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (g := fun n : ℕ => (n:ℝ)+1) (fun _ => by simp) tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/40)),
      eventually_ge_atTop (1:ℕ)] with K hk hK
  change Real.log ((K:ℝ)+1) / ((K:ℝ)+1) < 1/40 at hk
  have hp : (1:ℝ) ≤ K := by exact_mod_cast hK
  unfold interiorRadius
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < (K:ℝ))]
  linarith only [(div_lt_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp hk,hp]

theorem count_left_nonzero {n : ℕ} {ξ : Path} {a : ℝ}
    (h : kacEval ξ n a ≠ 0) (b : ℝ) :
    realRootCount (kacPolynomial ξ n) (Icc a b) = {t | t ∈ Ioc a b ∧ kacEval ξ n t = 0}.ncard := by
  have hp : kacPolynomial ξ n ≠ 0 := by
    intro he
    apply h
    rw [← kacPolynomial_eval,he,Polynomial.eval_zero]
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hp]
  congr 1
  ext t
  constructor
  · rintro ⟨⟨hl,hr⟩,ht⟩
    exact ⟨⟨hl.lt_of_ne (fun e => h (e.symm ▸ ht)),hr⟩,ht⟩
  · rintro ⟨⟨hl,hr⟩,ht⟩
    exact ⟨⟨hl.le,hr⟩,ht⟩

def interiorInterval (K : ℕ) := Icc (-interiorRadius K) (interiorRadius K)

theorem ae_stable_sections {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : IntervalDensity ν) (hi : Integrable (fun x : ℝ => x) ν) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ K : ℕ in atTop,
      ∀ n : ℕ, K ≤ n → n ≤ 2*K →
        realRootCount (kacPolynomial ξ K) (interiorInterval K) =
          realRootCount (kacPolynomial ξ n) (interiorInterval K) := by
  filter_upwards [ae_transverse hv hi (fun K => -interiorRadius K) interiorRadius] with ξ h
  filter_upwards [h,eventually_positive_interior,eventually_ge_atTop (1:ℕ)]
    with K hk hp hK
  obtain ⟨hc,ha,hb,ht⟩ := hk
  intro n hn hn'
  have ha₀ : kacEval ξ K (-interiorRadius K) ≠ 0 := abs_pos.mp ((jetTolerance_pos K).trans ha)
  have ha₁ : kacEval ξ n (-interiorRadius K) ≠ 0 := by
    have hh := (close_sections hK hn hn' hc (x := -interiorRadius K)
      (by rw [abs_neg,abs_of_pos hp])).1
    intro e
    rw [e,sub_zero] at hh
    exact (not_lt_of_ge ha.le) hh
  rw [interiorInterval,count_left_nonzero ha₀,count_left_nonzero ha₁]
  apply local_Ioc_ncard_eq_of_C1_close (by linarith) (jetTolerance_pos K)
    (contDiff_kacEval ξ K).continuous.continuousOn (contDiff_kacEval ξ n).continuous.continuousOn ha hb
  · exact fun _ hx => close_sections hK hn hn' hc (abs_le.mpr hx)
  · exact fun x hx => ht x ((abs_le.mpr hx).trans (interior_le_one K))

theorem inward_stable_sections {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    ∀ᵐ ξ ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ K : ℕ in atTop,
      ∀ n : ℕ, K ≤ n → n ≤ 2*K →
        realRootCount (kacPolynomial ξ K) (interiorInterval K) =
          realRootCount (kacPolynomial ξ n) (interiorInterval K) := by
  have hh := inward_heavy hp hL
  letI := hh.1
  exact ae_stable_sections (inward_interval_density hp hL) hh.2.2.1

end KacChapterSeven
