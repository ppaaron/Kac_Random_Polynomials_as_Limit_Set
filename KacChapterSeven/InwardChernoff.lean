import KacChapterSeven.EndpointMargins
import KacChapterSeven.StageEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def inner (x : Path) := normalizedRootCount x (Icc (-1) 1)
def outer (x : Path) := normalizedRootCount x {y | 1 < |y|}

theorem outer_tail_le_inner {ν : Measure ℝ} [IsProbabilityMeasure ν] (u : ℝ) (n : ℕ) :
    (iidCoefficientMeasure ν).real {x | u < outer x n} ≤
    (iidCoefficientMeasure ν).real {x | u < inner x n} := by
  have hm : Measurable (fun x => inner x n) :=
    ((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
      (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)).div_const _
  rw [← (measurePreserving_reverseCoefficientPrefix ν n).measureReal_preimage
    (measurableSet_lt (measurable_const (a := u)) hm).nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change u < normalizedRootCount (reverseCoefficientPrefix n x) _ _
  rw [count_eq_prefix (y := reverseKacCoefficients n x) (fun j hj => by
    change x (if j ≤ n then n-j else j) = x (n-j)
    rw [if_pos hj])]
  apply lt_of_lt_of_le hx
  unfold outer normalizedRootCount
  rw [← realRootCount_reverse_unit_eq_exterior]
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
  exact Nat.cast_le.mpr (realRootCount_mono _ (diff_subset.trans Ioo_subset_Icc_self))

def rho (L : ℝ) := (4*L+4.1)⁻¹
def gapShare (L : ℝ) := 1 - 4.1 * rho L
def floorI (L : ℝ) := gapShare L * (1/π) + 1.34 * rho L
def ceilingI (L : ℝ) := gapShare L * (1/π) + 2.02 * rho L
def ceilingO (L : ℝ) := d + rho L * (2.02 - 4.1 * (kacPressure kacCriticalTilt / kacCriticalTilt))

theorem rho_bounds {L : ℝ} (h : 30 ≤ L) : 0 < rho L ∧ rho L < 1 / 100 := by
  unfold rho
  rw [← one_div]
  exact ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

theorem tilt_ratio_bounds : 0 < kacPressure kacCriticalTilt / kacCriticalTilt ∧
    kacPressure kacCriticalTilt / kacCriticalTilt < 1 := by
  have hr := pressure_ratio_mono kacCriticalTilt_spec.1 critical_bracket.2.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2.36)] at hr
  constructor <;> linarith only [mean_bounds.2,inward_margins.2,hr,p236.2]

theorem d_decomposition : d = 1/kacCriticalTilt + kacPressure kacCriticalTilt/kacCriticalTilt := by
  rw [← add_div,eq_div_iff kacCriticalTilt_spec.1.ne']
  have h : kacCriticalTilt*d-kacPressure kacCriticalTilt = 1 := kacCriticalTilt_spec.2
  linarith

theorem ceiling_ranges {L : ℝ} (h : 30 ≤ L) :
    ceilingI L ∈ Ioo (0:ℝ) 2 ∧ ceilingO L ∈ Ioo (0:ℝ) 2 := by
  obtain ⟨hp,hq⟩ := rho_bounds h
  have hd : d < 1.5 := by
    rw [d_decomposition]
    have hv : 1/kacCriticalTilt < 0.5 :=
      (div_lt_iff₀ kacCriticalTilt_spec.1).mpr (by linarith [critical_bracket.1])
    linarith [tilt_ratio_bounds.2]
  have h₁ := mul_lt_mul_of_pos_left mean_bounds.2 hp
  have h₂ := mul_pos hp (show 0 < 1/π by positivity)
  have h₃ := mul_lt_mul_of_pos_left tilt_ratio_bounds.2 hp
  have h₄ := mul_pos hp tilt_ratio_bounds.1
  unfold ceilingI ceilingO gapShare
  constructor <;> constructor <;>
    linarith only [mean_bounds.1,mean_bounds.2,d_gt_mean,hd,hp,hq,h₁,h₂,h₃,h₄]

def exponentI (L u θ : ℝ) := gapShare L * kacPressure θ + 2.02 * θ * rho L - θ*u

/-- Single-degree estimate (C.32), after absorbing the o(log n) and the
arbitrarily small tolerance into a strict inequality on the exponent. -/
def InwardChernoff (L : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ u ∈ Ioo (0:ℝ) 3, ∀ θ ∈ Ioc (0:ℝ) 3, ∀ p : ℝ, -3 < p → exponentI L u θ < p →
    ∀ᶠ n : ℕ in atTop, (iidCoefficientMeasure ν).real {x | u < inner x n} ≤ (n:ℝ)^p

theorem small_tilt {L u : ℝ} (hu : ceilingI L < u) :
    ∃ θ ∈ Ioc (0:ℝ) 3, exponentI L u θ < 0 := by
  have h : HasDerivAt kacPressure (1/π) 0 := by
    rw [← deriv_kacPressure_zero_eq]
    exact (hasDerivAt_kacPressure le_rfl).differentiableAt.hasDerivAt
  have ht : Tendsto (fun t => gapShare L * (t⁻¹ * kacPressure t) + 2.02 * rho L)
      (𝓝[>] (0:ℝ)) (𝓝 (ceilingI L)) := by
    simpa only [smul_eq_mul,zero_add,kacPressure_zero,sub_zero,ceilingI] using
      (h.tendsto_slope_zero_right.const_mul (gapShare L)).add_const (2.02 * rho L)
  have ha : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  have hb : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 3 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨θ,hθ,hp,hlt⟩ := ((ht.eventually (eventually_lt_nhds hu)).and (ha.and hb)).exists
  refine ⟨θ,⟨hp,hlt.le⟩,?_⟩
  have hn := mul_lt_mul_of_pos_left hθ hp
  unfold exponentI
  field_simp at hn
  linarith

theorem critical_exponent {L u : ℝ} (hu : ceilingO L < u) :
    exponentI L u kacCriticalTilt < -1 := by
  have hp := kacCriticalTilt_spec.1
  unfold ceilingO at hu
  rw [d_decomposition] at hu
  field_simp at hu
  unfold exponentI gapShare
  linarith

end KacChapterSeven
