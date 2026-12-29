import KacLimitSet2611.PressureTilt

/-! The critical constant exists and is unique for the actual pressure.
This establishes the scalar analytic constant independently of any assertion
about the cumulant generating function of random-polynomial root counts. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KacLimitSet2611

noncomputable def kacTiltCost (θ : ℝ) : ℝ := θ * deriv kacPressure θ - kacPressure θ

theorem kacTiltCost_zero : kacTiltCost 0 = 0 := by simp [kacTiltCost, kacPressure_zero]

theorem continuousOn_kacTiltCost : ContinuousOn kacTiltCost (Ici 0) :=
  (continuousOn_id.mul continuousOn_deriv_kacPressure).sub continuousOn_kacPressure

theorem deriv_kacTiltCost {θ : ℝ} (hθ : 0 < θ) :
    deriv kacTiltCost θ = θ * deriv (deriv kacPressure) θ := by
  have hpos : 0 < deriv (deriv kacPressure) θ := by
    rw [deriv2_kacPressure hθ]
    exact mul_pos (by positivity) (integral_kacPressureCurvature_pos hθ.le)
  have hd := (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt
  have hh := ((hasDerivAt_id θ).mul hd).sub
    (hasDerivAt_kacPressure hθ.le).differentiableAt.hasDerivAt
  convert hh.deriv using 1
  simp only [id_eq, one_mul, add_sub_cancel_left]

theorem strictMonoOn_kacTiltCost : StrictMonoOn kacTiltCost (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_kacTiltCost
  intro θ hθ
  have hp : 0 < θ := by simpa only [interior_Ici, mem_Ioi] using hθ
  rw [deriv_kacTiltCost hp, deriv2_kacPressure hp]
  exact mul_pos hp (mul_pos (by positivity) (integral_kacPressureCurvature_pos hp.le))

theorem tendsto_kacTiltCost_atTop : Tendsto kacTiltCost atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (0:ℝ),
    tendsto_deriv_kacPressure_atTop.eventually (eventually_ge_atTop (b+kacPressure 1))]
    with θ hθ hb
  have hh := tilt_maximizes_kacRate hθ (show (0:ℝ) ≤ 1 by norm_num) rfl
  change b ≤ θ*deriv kacPressure θ-kacPressure θ
  nlinarith

theorem existsUnique_critical_tilt : ∃! θ : ℝ, 0 < θ ∧ kacTiltCost θ = 1 := by
  obtain ⟨R, hR, hcost⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_kacTiltCost_atTop.eventually (eventually_ge_atTop 1))).exists
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc hR.le
    (continuousOn_kacTiltCost.mono (fun _ hx => hx.1))
    (show (1:ℝ) ∈ Icc (kacTiltCost 0) (kacTiltCost R) from ⟨by rw [kacTiltCost_zero]; norm_num, hcost⟩)
  have hp : 0 < θ := by
    by_contra hn
    have hz : θ = 0 := le_antisymm (le_of_not_gt hn) hθ.1
    rw [hz, kacTiltCost_zero] at heq
    norm_num at heq
  refine ⟨θ, ⟨hp, heq⟩, ?_⟩
  intro η hη
  exact strictMonoOn_kacTiltCost.injOn hη.1.le hp.le (hη.2.trans heq.symm)

noncomputable def kacCriticalTilt : ℝ := Classical.choose existsUnique_critical_tilt

theorem kacCriticalTilt_spec : 0 < kacCriticalTilt ∧ kacTiltCost kacCriticalTilt = 1 :=
  (Classical.choose_spec existsUnique_critical_tilt).1

noncomputable def kacCriticalLevel : ℝ := deriv kacPressure kacCriticalTilt

theorem kacCriticalLevel_gt : 1/Real.pi < kacCriticalLevel := by
  have hh := strictMonoOn_deriv_kacPressure (show (0:ℝ) ∈ Ici 0 by simp)
    kacCriticalTilt_spec.1.le kacCriticalTilt_spec.1
  simpa only [deriv_kacPressure_zero_eq, kacCriticalLevel] using hh

theorem kacUpperRate_critical : kacUpperRate kacCriticalLevel = 1 := by
  rw [kacUpperRate_eq_tilt kacCriticalTilt_spec.1.le (show deriv kacPressure kacCriticalTilt =
    kacCriticalLevel from rfl)]
  have hc : kacCriticalLevel*kacCriticalTilt-kacPressure kacCriticalTilt = 1 := by
    simpa only [kacCriticalLevel, kacTiltCost, mul_comm] using kacCriticalTilt_spec.2
  rw [hc, ENNReal.ofReal_one]

theorem one_lt_kacUpperRate_of_critical_lt {a : ℝ} (ha : kacCriticalLevel < a) :
    1 < kacUpperRate a := by
  apply (one_lt_kacUpperRate_iff a).mpr
  refine ⟨kacCriticalTilt, kacCriticalTilt_spec.1.le, ?_⟩
  have hc := kacCriticalTilt_spec.2
  change kacCriticalTilt*kacCriticalLevel-kacPressure kacCriticalTilt = 1 at hc
  nlinarith [mul_pos (sub_pos.mpr ha) kacCriticalTilt_spec.1]

theorem kacUpperRate_base : kacUpperRate (1/Real.pi) = 0 := by
  rw [kacUpperRate_eq_tilt (θ := 0) (by norm_num) deriv_kacPressure_zero_eq]
  simp [kacPressure_zero]

theorem kacUpperRate_lt_one_of_lt_critical {a : ℝ} (ha : a < kacCriticalLevel) :
    kacUpperRate a < 1 := by
  by_cases hbase : a ≤ 1/Real.pi
  · have hh := kacUpperRate_mono hbase
    rw [kacUpperRate_base] at hh
    exact hh.trans_lt (by norm_num)
  · obtain ⟨θ, ⟨hθ, ht⟩, _⟩ := existsUnique_positive_tilt (lt_of_not_ge hbase)
    have hlt : θ < kacCriticalTilt := by
      by_contra hn
      have hm := strictMonoOn_deriv_kacPressure.monotoneOn
        kacCriticalTilt_spec.1.le hθ.le (le_of_not_gt hn)
      change kacCriticalLevel ≤ deriv kacPressure θ at hm
      rw [ht] at hm
      linarith
    have hc := strictMonoOn_kacTiltCost hθ.le kacCriticalTilt_spec.1.le hlt
    rw [kacCriticalTilt_spec.2] at hc
    rw [kacUpperRate_eq_tilt hθ.le ht]
    apply (ENNReal.ofReal_lt_one).mpr
    simpa only [kacTiltCost, ht, mul_comm] using hc

theorem kacUpperRate_eq_one_iff (a : ℝ) :
    kacUpperRate a = 1 ↔ a = kacCriticalLevel := by
  constructor
  · intro h
    rcases lt_trichotomy a kacCriticalLevel with hlt | heq | hgt
    · exact False.elim ((ne_of_lt (kacUpperRate_lt_one_of_lt_critical hlt)) h)
    · exact heq
    · exact False.elim ((ne_of_gt (one_lt_kacUpperRate_of_critical_lt hgt)) h)
  · rintro rfl
    exact kacUpperRate_critical

/-- The real-valued rate, with finiteness already established in PressureGrowth. -/
noncomputable def kacRate (a : ℝ) : ℝ := (kacUpperRate a).toReal

/-- Exact agreement with the manuscript's real supremum, including subcritical levels. -/
theorem kacRate_eq_sup (a : ℝ) :
    kacRate a = sSup ((fun θ : ℝ => a*θ-kacPressure θ) '' Ici 0) := by
  have hn : ((fun θ : ℝ => a*θ-kacPressure θ) '' Ici 0).Nonempty :=
    ⟨a*0-kacPressure 0, 0, by simp, rfl⟩
  apply Eq.symm
  apply IsLUB.csSup_eq _ hn
  constructor
  · rintro r ⟨θ, hθ, rfl⟩
    have hh : ENNReal.ofReal (a*θ-kacPressure θ) ≤ kacUpperRate a :=
      le_iSup_of_le θ (le_iSup_of_le hθ le_rfl)
    by_cases hr : 0 ≤ a*θ-kacPressure θ
    · have ht := ENNReal.toReal_mono (kacUpperRate_ne_top a) hh
      simpa only [ENNReal.toReal_ofReal hr, kacRate] using ht
    · exact (le_of_not_ge hr).trans ENNReal.toReal_nonneg
  · intro b hb
    have hzero : 0 ≤ b := by
      apply hb
      exact ⟨0, by simp, by simp [kacPressure_zero]⟩
    have hh : kacUpperRate a ≤ ENNReal.ofReal b := by
      apply iSup_le
      intro θ
      apply iSup_le
      intro hθ
      exact ENNReal.ofReal_le_ofReal (hb ⟨θ, hθ, rfl⟩)
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa only [ENNReal.toReal_ofReal hzero, kacRate] using ht

theorem kacRate_eq_one_iff (a : ℝ) : kacRate a = 1 ↔ a = kacCriticalLevel := by
  constructor
  · intro h
    apply (kacUpperRate_eq_one_iff a).mp
    rw [← ENNReal.ofReal_toReal (kacUpperRate_ne_top a)]
    change ENNReal.ofReal (kacRate a) = 1
    rw [h, ENNReal.ofReal_one]
  · rintro rfl
    simp only [kacRate, kacUpperRate_critical, ENNReal.toReal_one]

/-- Only the stochastic pressure identification and exponential integrability
remain as analytic inputs to the upper endpoint bound. -/
theorem ae_limsup_le_kacCriticalLevel_of_pressure_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ}
    (hnonneg : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 ≤ X n ω / Real.log n)
    (hint : ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ n in atTop,
      Integrable (fun ω => Real.exp (θ*X n ω)) μ)
    (hlim : ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun n : ℕ => cgf (X n) μ θ / Real.log n) atTop (𝓝 (kacPressure θ))) :
    ∀ᵐ ω ∂μ, limsup (fun n => X n ω / Real.log n) atTop ≤ kacCriticalLevel :=
  ae_limsup_le_of_pressure_limit (fun _ => one_lt_kacUpperRate_of_critical_lt)
    hnonneg hint hlim

end KacLimitSet2611
