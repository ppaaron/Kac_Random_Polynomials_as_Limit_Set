import KacChapterSeven.EndpointProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem dyadic_interval_budget {t : ℝ} (ht : 0 < t) :
    Summable (fun v : ℕ => 9/logStep (2^v)^2 + 2 * Real.exp (-(t*logStep (2^v)))) := by
  have h₁ (v : ℕ) : dyadicLogScale v ≤ logStep (2^v) := by
    rw [dyadicLogScale_eq, logStep]
    push_cast
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by simp)
  have h₂ (v : ℕ) : ((v:ℝ)+1) / 4 ≤ logStep (2^v) := by
    rcases Nat.eq_zero_or_pos v with h|h
    · subst v
      norm_num [logStep]
      linarith [Real.log_two_gt_d9]
    apply le_trans _ (h₁ v)
    rw [dyadicLogScale_eq]
    have h' : (1:ℝ) ≤ v := by exact_mod_cast h
    linarith only [h',mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) v)]
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((summable_square_shift 144).add ((summable_dyadicLogScale_exp ht).mul_left 2))
  intro v
  apply add_le_add
  · apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9) (by positivity)
      (pow_le_pow_left₀ (by positivity) (h₂ v) 2)).trans_eq
    field_simp
    ring
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (h₁ v) ht.le])

theorem inward_values {m b : Path} {L σ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hσ : |σ| = 1) : ValueAtScales (inwardLaw m b) σ := by
  intro c hc δ hd
  let ν := inwardLaw m b
  letI : IsProbabilityMeasure ν := (inward_heavy hp hL).1
  let t := min (c/3) (min (δ/3) 1)
  have ht : 0 < t := lt_min (div_pos hc.1 (by norm_num)) (lt_min (by positivity) zero_lt_one)
  have ht' : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hct : 3*t ≤ c := by unfold t; linarith only [min_le_left (c/3) (min (δ/3) 1)]
  have hdt : 3*t ≤ δ := by
    have hh : t ≤ δ/3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hh]
  have hzero : ∀ᵐ x ∂iidCoefficientMeasure ν, x 0 ≠ 0 := by
    have hν : ν {0} = 0 := (inward_heavy hp hL).2.1 (measure_singleton _)
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).quasiMeasurePreserving.ae
      (show ∀ᵐ y ∂ν, y ≠ 0 by rw [ae_iff]; simpa using hν)
  have hgood : ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ v : ℕ in atTop,
      x 0 ≠ 0 → ∀ n : ℕ, 2^v ≤ n → n ≤ 2*2^v →
        EndpointValue (signedKacCoefficients σ x) n (stripWidth (2^v) c) (δ*logStep (2^v)) :=
    ae_eventually_of_eventually_summable_exceptions _ _ (dyadic_interval_budget ht)
      (scale_probability hp hL hσ hc ht ht' hct hdt)
  filter_upwards [hzero,hgood] with ξ hξ hx
  exact hx.mono fun _ hv => hv hξ

theorem inward_endpoint_negligible {m b : Path} {L σ ε : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hσ : |σ| = 1) (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ v : ℕ in atTop,
      ∀ n : ℕ, 2^v ≤ n → n ≤ 2*2^v →
        stripCount (signedKacCoefficients σ x) n (stripWidth (2^v) 20) ≤ ε*logStep (2^v) :=
  strip_small (inward_values hp hL hσ) he

theorem inward_count_increment {m b : Path} {L ε : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ v : ℕ in atTop,
      ∀ n : ℕ, 2^v ≤ n → n ≤ 2*2^v →
        |(realRootCount (kacPolynomial x n) (Icc (-1) 1) : ℝ) -
          realRootCount (kacPolynomial x (2^v)) (Icc (-1) 1)| ≤ ε * logStep (2^v) := by
  filter_upwards [inward_endpoint_negligible hp hL (by norm_num : |(1:ℝ)| = 1) (half_pos he),
    inward_endpoint_negligible hp hL (by norm_num : |(-1:ℝ)| = 1) (half_pos he),
    inward_stable_sections hp hL] with x hp' hn' hs
  filter_upwards [hp',hn',degree_growth.eventually hs] with v hpos hneg hv
  intro n hn hu
  let K := (2:ℕ)^v
  obtain ⟨ha,hb⟩ := interval_count_split K n x
  obtain ⟨ha',hb'⟩ := interval_count_split K K x
  rw [hv n hn hu] at ha' hb'
  have hk : K ≤ 2*K := by omega
  rw [abs_le]
  constructor <;> linarith only [ha,hb,ha',hb',hpos n hn hu,hneg n hn hu,
    hpos K le_rfl hk,hneg K le_rfl hk]

theorem inward_oscillation {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hc : InwardChernoff L (inwardLaw m b)) :
    DyadicOscillation (inwardLaw m b) :=
  oscillation_from_values hp hL hc (inward_values hp hL (by norm_num))
    (inward_values hp hL (by norm_num))

def InwardTwoEstimates : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ m b, InwardParameters L m b →
    InwardChernoff L (inwardLaw m b) ∧ DyadicLower L (inwardLaw m b)

theorem inward_estimates_from_two (h : InwardTwoEstimates) : InwardEstimates := by
  filter_upwards [h,eventually_ge_atTop (30:ℝ)] with L hv hL
  intro m b hp
  obtain ⟨hc,hl⟩ := hv m b hp
  exact ⟨hc,hl,inward_oscillation hp hL hc⟩

theorem example_two_of_two_estimates (h : InwardTwoEstimates) : ExampleTwo :=
  example_two_of_estimates (inward_estimates_from_two h)

end KacChapterSeven
