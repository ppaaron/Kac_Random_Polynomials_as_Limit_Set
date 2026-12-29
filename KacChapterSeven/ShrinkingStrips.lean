import KacChapterSeven.EndpointReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def ValueAtScales (ν : Measure ℝ) (σ : ℝ) : Prop :=
  ∀ c ∈ Ioc (0:ℝ) 20, ∀ δ > 0,
    ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ v : ℕ in atTop,
      ∀ n : ℕ, 2^v ≤ n → n ≤ 2*2^v →
        EndpointValue (signedKacCoefficients σ x) n (stripWidth (2^v) c) (δ*logStep (2^v))

theorem degree_growth : Tendsto (fun v : ℕ => (2:ℕ)^v) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem logStep_growth : Tendsto logStep atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (g := fun n : ℕ => (n:ℝ)+1) (fun _ => by simp) tendsto_natCast_atTop_atTop)

theorem strip_admissible {c : ℝ} (hc : c ∈ Ioc (0:ℝ) 20) :
    ∀ᶠ v : ℕ in atTop, 0 < stripWidth (2^v) c ∧ stripWidth (2^v) c ≤ 1 := by
  filter_upwards [degree_growth.eventually eventually_positive_interior,
    (logStep_growth.comp degree_growth).eventually (eventually_gt_atTop 0)] with v hv hlog
  change 0 < logStep (2^v) at hlog
  have hh : stripWidth (2^v) 20 < 1 := sub_pos.mp hv
  unfold stripWidth at *
  have hp := hc.1
  exact ⟨by positivity,(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2 hlog.le)
    (by positivity)).trans hh.le⟩

theorem strip_estimate {ν : Measure ℝ} {σ : ℝ} (h : ValueAtScales ν σ) (j : ℕ)
    {c ε : ℝ} (hc : c ∈ Ioc (0:ℝ) 20) (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ v : ℕ in atTop,
      ∀ n : ℕ, 2^v ≤ n → n ≤ 2*2^v →
        stripCount (signedKacCoefficients σ x) n (stripWidth (2^v) c) * Real.log 2 ≤
          (ε + 8*c*(3/4)^j)*logStep (2^v) := by
  induction j generalizing c ε with
  | zero =>
    filter_upwards [h c hc ε he] with x hx
    filter_upwards [hx,strip_admissible hc] with v hv hs
    intro n hn hn'
    have he' := terminal_strip (hv n hn hn') hs.1 hs.2
    apply he'.trans
    have hle : (n:ℝ) ≤ 2*((↑((2:ℕ)^v)):ℝ) := by exact_mod_cast hn'
    have hl := mul_le_mul_of_nonneg_right hle hs.1.le
    have hid : (↑((2:ℕ)^v):ℝ) * stripWidth (2^v) c = c*logStep (2^v) := by
      unfold stripWidth
      field_simp
    rw [pow_zero]
    linarith only [hl,hid]
  | succ j ih =>
    have hc' : 3/4*c ∈ Ioc (0:ℝ) 20 := ⟨by linarith [hc.1],by linarith [hc.2]⟩
    have hp : 0 < ε/4 := by positivity
    filter_upwards [h c hc _ hp, ih hc' (half_pos he)] with x hx hy
    filter_upwards [hx,hy,strip_admissible hc,
      (logStep_growth.comp degree_growth).eventually (eventually_ge_atTop (3/(ε/4)))]
        with v hv hw hs hl
    intro n hn hn'
    have ht := advance_strip (hv n hn hn') hs.1 hs.2
    have hb := hw n hn hn'
    rw [show stripWidth (2^v) (3/4*c) = 3/4*stripWidth (2^v) c by unfold stripWidth; ring] at hb
    change 3/(ε/4) ≤ logStep (2^v) at hl
    rw [pow_succ]
    linarith only [ht,hb,(div_le_iff₀ hp).mp hl]

theorem strip_small {ν : Measure ℝ} {σ : ℝ} (h : ValueAtScales ν σ) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure ν, ∀ᶠ v : ℕ in atTop,
      ∀ n : ℕ, 2^v ≤ n → n ≤ 2*2^v →
        stripCount (signedKacCoefficients σ x) n (stripWidth (2^v) 20) ≤ ε*logStep (2^v) := by
  have hp : 0 < ε * Real.log 2 := mul_pos he (Real.log_pos (by norm_num))
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).eventually (eventually_lt_nhds (show 0 < ε*Real.log 2/320 by positivity))).exists
  filter_upwards [strip_estimate h j (by constructor <;> norm_num : (20:ℝ) ∈ Ioc 0 20)
    (half_pos hp)] with x hx
  filter_upwards [hx] with v hv
  intro n hn hn'
  apply le_of_mul_le_mul_right _ (by linarith [Real.log_two_gt_d9] : (0:ℝ)<Real.log 2)
  apply (hv n hn hn').trans
  rw [mul_right_comm ε]
  exact mul_le_mul_of_nonneg_right (by linarith only [hj])
    (Real.log_nonneg (by simp))

end KacChapterSeven
