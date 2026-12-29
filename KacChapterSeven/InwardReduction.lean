import KacChapterSeven.InwardTails
import KacChapterSeven.InwardLaw
import KacChapterSeven.Preservation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def DyadicLower (L : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂iidCoefficientMeasure ν,
    ∀ᶠ k : ℕ in atTop, floorI L - ε ≤ inner x (2^k)

def DyadicOscillation (ν : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂iidCoefficientMeasure ν,
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2^(k+1) →
      |inner x n - inner x (2^k)| ≤ ε

theorem inner_sandwich {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {L : ℝ} (hL : 30 ≤ L) (hc : InwardChernoff L ν)
    (hl : DyadicLower L ν) (ho : DyadicOscillation ν)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ n in atTop,
      floorI L - ε ≤ inner x n ∧ inner x n ≤ ceilingI L + ε := by
  have hh := half_pos he
  filter_upwards [hl _ hh, dyadic_upper_ae hL hc hh, ho _ hh] with x h₁ h₂ h₃
  obtain ⟨a,ha⟩ := eventually_atTop.mp (h₁.and (h₂.and h₃))
  filter_upwards [eventually_ge_atTop ((2:ℕ)^a)] with n hn
  obtain ⟨k,hk,hn₁,hn₂⟩ := degree_in_window (pow_right_strictMono₀ (by norm_num : (1:ℕ) < 2)) hn
  obtain ⟨hb,hc',hd⟩ := ha k hk
  obtain ⟨hf,hg⟩ := abs_le.mp (hd n hn₁ hn₂)
  constructor <;> linarith only [hb,hc',hf,hg]

/-- The actual bounds (C.33), (C.34) give quantitative strict endpoint shifts. -/
theorem inward_separation {L : ℝ} (hL : 30 ≤ L) :
    1/π + 0.03 * rho L < floorI L ∧
    ceilingI L + ceilingO L < 1/π + d - 0.02 * rho L := by
  have hp := (rho_bounds hL).1
  have hu := mul_lt_mul_of_pos_right inward_margins.1 hp
  have hv := mul_lt_mul_of_pos_right inward_margins.2 hp
  unfold floorI ceilingI ceilingO gapShare
  constructor <;> linarith only [hu,hv,hp]

theorem inward_limits {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ} (hL : 30 ≤ L)
    (hc : InwardChernoff L ν) (hl : DyadicLower L ν) (ho : DyadicOscillation ν) :
    ∀ᵐ x ∂iidCoefficientMeasure ν,
      IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount x univ) ∧
      floorI L ≤ liminf (normalizedRootCount x univ) atTop ∧
      limsup (normalizedRootCount x univ) atTop ≤ ceilingI L + ceilingO L := by
  have h₁ := ae_all_iff.mpr (fun k : ℕ => inner_sandwich hL hc hl ho (budget_pos k))
  have h₂ := ae_all_iff.mpr (fun k : ℕ => outer_upper_ae hL hc (budget_pos k))
  filter_upwards [h₁,h₂] with x h₁' h₂'
  have hall (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      floorI L - ε ≤ normalizedRootCount x univ n ∧
      normalizedRootCount x univ n ≤ ceilingI L + ceilingO L + ε := by
    obtain ⟨k,hk⟩ := (budget_summable.tendsto_atTop_zero.eventually
      (eventually_lt_nhds (half_pos he))).exists
    filter_upwards [h₁' k,h₂' k] with n hu hv
    rw [normalizedRootCount_inner_add_exterior]
    unfold inner at hu
    unfold outer at hv
    constructor <;> linarith only [hu.1,hu.2,hv,hk,he,normalizedRootCount_nonneg x {y | 1 < |y|} n]
  have hlo : IsBoundedUnder (· ≥ ·) atTop (normalizedRootCount x univ) :=
    ⟨floorI L - 1, (hall 1 zero_lt_one).mono fun _ h => h.1⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount x univ) :=
    ⟨ceilingI L + ceilingO L + 1,(hall 1 zero_lt_one).mono fun _ h => h.2⟩
  refine ⟨hhi,le_of_forall_pos_le_add fun ε he => ?_,le_of_forall_pos_le_add fun ε he => ?_⟩
  · have h := le_liminf_of_le hhi.isCoboundedUnder_ge ((hall ε he).mono fun _ h => h.1)
    linarith
  · exact limsup_le_of_le hlo.isCoboundedUnder_le ((hall ε he).mono fun _ h => h.2)

def InwardEstimates : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ m b, InwardParameters L m b →
    InwardChernoff L (inwardLaw m b) ∧ DyadicLower L (inwardLaw m b) ∧
    DyadicOscillation (inwardLaw m b)

theorem example_two_of_estimates (h : InwardEstimates) : ExampleTwo := by
  filter_upwards [h,eventually_ge_atTop (30:ℝ)] with L he hL
  refine ⟨inward_parameters_exist L,fun m b hp => ?_⟩
  have hh := inward_heavy hp hL
  letI := hh.1
  refine ⟨marks_abs_ae hp hL,hh,?_⟩
  obtain ⟨hc,hl,ho⟩ := he m b hp
  filter_upwards [inward_limits hL hc hl ho] with x hx
  have hlow : IsBoundedUnder (· ≥ ·) atTop (normalizedRootCount x univ) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n in atTop, 0 ≤ normalizedRootCount x univ n
    exact Eventually.of_forall (normalizedRootCount_nonneg x univ)
  refine ⟨hx.1,lt_of_lt_of_le ?_ hx.2.1,liminf_le_limsup hx.1 hlow,lt_of_le_of_lt hx.2.2 ?_⟩
  · linarith only [(rho_bounds hL).1,(inward_separation hL).1]
  · linarith only [(rho_bounds hL).1,(inward_separation hL).2]

end KacChapterSeven
