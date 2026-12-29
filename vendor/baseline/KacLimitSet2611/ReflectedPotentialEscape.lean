import KacLimitSet2611.ReflectedStoppedDrift

/-! A nonnegative potential with downward drift cannot diverge in excursions
that avoid its low sublevel set. -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

private theorem eventually_high_stopped_of_no_low {a R T : ℝ} {Z : ℕ → ℝ × ℝ} {N : ℕ}
    (hlow : ∀ t, R < lindleyPotential a (reflectedWalk Z (N+t)))
    (hhigh : ∃ t, T ≤ lindleyPotential a (reflectedWalk Z (N+t))) :
    ∃ t, T ≤ lindleyPotential a
      (stoppedReflectedWalk {w | R < lindleyPotential a w ∧ lindleyPotential a w < T} Z N t) := by
  classical
  refine ⟨Nat.find hhigh, ?_⟩
  have hBefore (j : ℕ) (hj : j < Nat.find hhigh) :
      reflectedWalk Z (N+j) ∈ {w | R < lindleyPotential a w ∧ lindleyPotential a w < T} :=
    ⟨hlow j, lt_of_not_ge (Nat.find_min hhigh hj)⟩
  rw [stoppedReflectedWalk_eq_at_first_exit _ _ _ _ hBefore]
  exact Nat.find_spec hhigh

/-- If a tail never reaches the low sublevel set, its potential is almost surely bounded. -/
theorem ae_bounded_potential_of_no_low {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ n, Measurable (Z n)) (hZ : ∀ n, MemLp (Z n) 2 μ) (hi : iIndepFun Z μ)
    {a R : ℝ} (ha : 0 ≤ a)
    (hDrift : ∀ n w, R < lindleyPotential a w →
      (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z n ω)) ∂μ) ≤ lindleyPotential a w)
    (N : ℕ) :
    ∀ᵐ ω ∂μ, (∀ t, R < lindleyPotential a (reflectedWalk (fun j => Z j ω) (N+t))) →
      ∃ B : ℝ, ∀ t, lindleyPotential a (reflectedWalk (fun j => Z j ω) (N+t)) ≤ B := by
  classical
  let V := lindleyPotential a
  let W := fun (n : ℕ) ω => reflectedWalk (fun j => Z j ω) n
  let E : Set Ω := {ω | (∀ t, R < V (W (N+t) ω)) ∧ ∀ B : ℝ, ∃ t, B < V (W (N+t) ω)}
  let M := ∫ ω, V (W N ω) ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => lindleyPotential_nonneg ha _)
  have hbound (T : ℝ) (hT : 0 < T) : μ E ≤ ENNReal.ofReal (M/T) := by
    let D := {w | R < V w ∧ V w < T}
    let Y := fun (t : ℕ) ω => stoppedReflectedWalk D (fun j => Z j ω) N t
    let G := fun t => {ω | T ≤ V (Y t ω)}
    have hD : MeasurableSet D :=
      (measurableSet_lt measurable_const (measurable_lindleyPotential _)).inter
        (measurableSet_lt (measurable_lindleyPotential _) measurable_const)
    have hG : Monotone G := by
      apply monotone_nat_of_le_succ
      intro t ω hω
      have hn : Y t ω ∉ D := fun h => (not_lt_of_ge hω) h.2
      change T ≤ V (stoppedReflectedWalk D (fun j => Z j ω) N (t+1))
      rw [stoppedReflectedWalk,if_neg hn]
      exact hω
    have hEG : E ⊆ ⋃ t, G t := by
      intro ω hω
      obtain ⟨t,ht⟩ := hω.2 T
      exact mem_iUnion.mpr (eventually_high_stopped_of_no_low hω.1 ⟨t,ht.le⟩)
    apply (measure_mono hEG).trans
    rw [hG.measure_iUnion]
    apply iSup_le
    intro t
    have hV : Integrable (fun ω => V (Y t ω)) μ :=
      integrable_lindleyPotential (memLp_stoppedReflectedWalk hm hZ hD N t) ha
    have hMarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => lindleyPotential_nonneg ha (Y t ω)) hV T
    have hStopped : (∫ ω, V (Y t ω) ∂μ) ≤ M :=
      integral_stoppedPotential_le hm hZ hi hD ha (fun n w hw => hDrift n w hw.1) N t
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (G t))]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hT).2
    simpa only [mul_comm T] using hMarkov.trans hStopped
  have hzero : μ E = 0 := by
    by_contra hn
    let p := μ.real E
    have hp : 0 < p := ENNReal.toReal_pos hn (measure_ne_top μ E)
    let T := (M+1)/p
    have hT : 0 < T := by dsimp [T]; positivity
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound T hT)
    rw [ENNReal.toReal_ofReal (div_nonneg hM hT.le)] at h
    have h' := (le_div_iff₀ hT).mp (show p ≤ M/T from h)
    have hEq : p*T = M+1 := by dsimp [T]; field_simp
    linarith only [h',hEq]
  have hAE : ∀ᵐ ω ∂μ, ω ∉ E := ae_iff.mpr (by simpa using hzero)
  filter_upwards [hAE] with ω hω hl
  by_contra hn
  exact hω ⟨hl,fun B => by
    by_contra he
    apply hn
    exact ⟨B,fun t => le_of_not_gt (fun ht => he ⟨t,ht⟩)⟩⟩

end KacLimitSet2611

