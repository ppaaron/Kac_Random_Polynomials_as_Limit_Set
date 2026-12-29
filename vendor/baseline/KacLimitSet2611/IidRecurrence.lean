import KacLimitSet2611.ReflectedWalk
import KacLimitSet2611.LastExit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Complete regeneration argument for the actual iid-driven reflected walk.
Divergence of return probabilities is the analytic input; almost-sure recurrence is the output. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

def reflectedEscape : Set (ℕ → ℝ × ℝ) :=
  {Z | ∀ k, reflectedWalk Z (k+1) ≠ (0,0)}

theorem measurableSet_reflectedEscape : MeasurableSet reflectedEscape := by
  unfold reflectedEscape
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun k =>
    ((measurable_reflectedWalk (fun j => measurable_pi_apply j) (k+1))
      (measurableSet_singleton (0,0))).compl

theorem reflectedWalk_lastExit_eq {Ω : Type*} (Z : ℕ → Ω → ℝ × ℝ) (n : ℕ) :
    lastExit (fun k ω => reflectedWalk (fun j => Z j ω) k) (0,0) n =
      {ω | reflectedWalk (fun j => Z j ω) n = (0,0)} ∩
        (fun ω j => Z (n+j) ω) ⁻¹' reflectedEscape := by
  ext ω
  constructor
  · rintro ⟨hn, hfuture⟩
    refine ⟨hn, ?_⟩
    intro k hk
    apply hfuture (n+(k+1)) (by omega)
    exact (reflectedWalk_restart hn (k+1)).trans hk
  · rintro ⟨hn, ht⟩
    refine ⟨hn, ?_⟩
    intro k hk heq
    apply ht (k-n-1)
    rw [← reflectedWalk_restart hn (k-n-1+1)]
    have ht : n+(k-n-1+1) = k := by omega
    rwa [ht]

/-- The complete last-exit factorization, proved from iid noise and pathwise regeneration. -/
theorem iid_reflectedWalk_lastExit_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (n : ℕ) :
    μ (lastExit (fun k ω => reflectedWalk (fun j => Z j ω) k) (0,0) n) =
      μ {ω | reflectedWalk (fun j => Z j ω) n = (0,0)} *
        μ ((fun ω j => Z j ω) ⁻¹' reflectedEscape) := by
  rw [reflectedWalk_lastExit_eq]
  have hfact := (indep_reflectedWalk_tail hm hi n).measure_inter_preimage_eq_mul
    ({(0,0)} : Set (ℝ × ℝ)) reflectedEscape (measurableSet_singleton _)
      measurableSet_reflectedEscape
  have hidtail := (identDistrib_iid_tail hi hid n).measure_mem_eq measurableSet_reflectedEscape
  change μ ({ω | reflectedWalk (fun j => Z j ω) n = (0,0)} ∩
      (fun ω j => Z (n+j) ω) ⁻¹' reflectedEscape) =
    μ {ω | reflectedWalk (fun j => Z j ω) n = (0,0)} *
      μ ((fun ω j => Z (n+j) ω) ⁻¹' reflectedEscape) at hfact
  rwa [hidtail] at hfact

/-- For iid reflected walks, divergent return probabilities imply almost-sure infinite returns. -/
theorem ae_reflectedWalk_recurrent_of_divergent_returns {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ)
    (hdiv : ∑' n, μ {ω | reflectedWalk (fun j => Z j ω) n = (0,0)} = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, reflectedWalk (fun j => Z j ω) n = (0,0) :=
  ae_frequent_returns_of_last_exit_factorization (measurable_reflectedWalk hm)
    (fun _ => reflectedWalk_zero _) (iid_reflectedWalk_lastExit_measure hm hi hid) hdiv

theorem divergent_returns_of_ae_frequent {Ω S : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → S} {s : S}
    (hrec : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, W n ω = s) :
    ∑' n, μ {ω | W n ω = s} = ⊤ := by
  by_contra hfinite
  have hbad := ae_eventually_notMem hfinite
  obtain ⟨ω, hω, hbadω⟩ := (hrec.and hbad).exists
  exact hω hbadω

/-- A complete equivalence for iid noise, with no moment, centering, or support premise. -/
theorem iid_reflectedWalk_recurrence_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) :
    (∀ᵐ ω ∂μ, ∃ᶠ n in atTop, reflectedWalk (fun j => Z j ω) n = (0,0)) ↔
      ∑' n, μ {ω | reflectedWalk (fun j => Z j ω) n = (0,0)} = ⊤ :=
  ⟨divergent_returns_of_ae_frequent, ae_reflectedWalk_recurrent_of_divergent_returns hm hi hid⟩

/-- The same theorem for the exact coefficient process used by the lower-limit theorem. -/
theorem ae_pairedLindley_recurrent_of_divergent_returns {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ j, Measurable (ξ j)) (hi : iIndepFun ξ μ)
    (hid : ∀ j, IdentDistrib (ξ j) (ξ 0) μ μ) (σ : ℝ)
    (hdiv : ∑' n, μ {ω | pairedLindley (fun j => σ * ξ (2*j+1) ω)
      (fun j => σ * ξ (2*j) ω) n = (0,0)} = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ m in atTop, pairedLindley (fun j => σ * ξ (2*j+1) ω)
      (fun j => σ * ξ (2*j) ω) (m+1) = (0,0) := by
  let Z : ℕ → Ω → ℝ × ℝ := fun j ω => pairedNoise σ (ξ (2*j+1) ω) (ξ (2*j) ω)
  have hmZ (j : ℕ) : Measurable (Z j) :=
    (measurable_pairedNoise_map σ).comp (measurable_coefficientBlock hm j)
  have hW (ω : Ω) (n : ℕ) : reflectedWalk (fun j => Z j ω) n =
      pairedLindley (fun j => σ * ξ (2*j+1) ω) (fun j => σ * ξ (2*j) ω) n :=
    reflectedWalk_pairedNoise (fun j => ξ j ω) σ n
  have hdivZ : ∑' n, μ {ω | reflectedWalk (fun j => Z j ω) n = (0,0)} = ⊤ := by
    simpa only [hW] using hdiv
  have hrec := ae_reflectedWalk_recurrent_of_divergent_returns hmZ
    (iIndepFun_pairedNoise hm hi σ) (fun j => identDistrib_pairedNoise hi hid σ j 0) hdivZ
  filter_upwards [hrec] with ω hω
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, hret⟩ := frequently_atTop.mp hω (N+1)
  refine ⟨n-1, by omega, ?_⟩
  have heq : n-1+1 = n := by omega
  rw [heq, ← hW ω n]
  exact hret

end KacLimitSet2611
