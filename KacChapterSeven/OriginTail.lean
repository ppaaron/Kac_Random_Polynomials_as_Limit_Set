import KacChapterSeven.OriginBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem sqrt_log_gap {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, (Real.log T)^2 ≤ δ*√T := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0:ℝ) < 1/2)).bound hδ] with T hT
  simpa only [Real.rpow_two,←Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log T)),
    abs_of_nonneg (Real.sqrt_nonneg _)] using hT

theorem origin_decay {B ε : ℝ} (hb : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log T ∧ B ≤ √T ∧ B*√T ≤ T ∧
      660*(B*√T)*(Real.log T)^2 ≤ ε*T := by
  have hb' : 0 < B := by linarith
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop B),eventually_ge_atTop 0,
    sqrt_log_gap (by positivity : 0 < ε/(660*B))] with T h₁ h₂ h₃ h₄
  refine ⟨h₁,h₂,(mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt h₃),?_⟩
  apply (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 660*(B*√T))).trans_eq
  calc
    _ = ε*(√T)^2 := by field_simp
    _ = _ := by rw [Real.sq_sqrt h₃]

def originExcess (n : ℕ) (ε : ℝ) :=
  {ξ : Path | ∃ α : Path, (∀ i, |α i| = 1) ∧ ε*Real.log n <
    (realRootCount (kacPolynomial (fun i => α i*ξ i) n)
      (Icc 0 (originRadius (Real.log (Real.log n)))) : ℝ)}

theorem origin_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : Integrable (fun x : ℝ => x) ν) (hd : IntervalDensity ν)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (iidCoefficientMeasure ν).real (originExcess n ε) ≤ (n:ℝ)^(-A) := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let B := A+3
  have hb : 1 ≤ B := by unfold B; linarith
  filter_upwards [origin_deletion_small hv hd A, ht.eventually (origin_decay hb hε)]
    with n h h'
  change 1 ≤ Real.log (Real.log n) ∧ B ≤ √(Real.log n) ∧ B*√(Real.log n) ≤ Real.log n ∧
    660*(B*√(Real.log n))*(Real.log (Real.log n))^2 ≤ ε*Real.log n at h'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h'
  apply le_trans _ h
  refine measureReal_mono ?_
  rintro ξ ⟨α,hα,hr⟩
  have hs := hb.trans h₂
  change (A+1)*√(Real.log n) ≤ ((originDeletion (√(Real.log n)) n ξ).card:ℝ)
  refine le_of_not_gt fun he => hr.not_ge ((origin_budget ξ α hα (s:=√(Real.log n)) h₁
    (le_mul_of_one_le_left (by positivity) hb) (h₃.trans (Real.log_le_self (by positivity)))
    (Real.log_le_log (by positivity) h₃) ?_).trans h₄)
  unfold B
  linarith only [he,hs]

end KacChapterSeven
