import KacChapterSeven.GapLower

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

theorem inward_dyadic_lower {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) : DyadicLower L (inwardLaw m b) :=
  lower_of_gaps hp hL (gap_lower hp (by linarith))

theorem inward_all_lower {m b : Path} {L ε : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) (he : 0 < ε) :
    ∀ᵐ x ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ n in atTop, floorI L - ε ≤ inner x n := by
  by_cases hh : floorI L - ε ≤ 0
  · exact ae_of_all _ (fun x => Eventually.of_forall (fun n =>
      hh.trans (normalizedRootCount_nonneg x _ n)))
  have hpos := lt_of_not_ge hh
  have he' : 0 < ε/4 := by positivity
  have hl := inward_dyadic_lower hp hL _ he'
  have ht : Tendsto (fun v : ℕ => ε/2*(v:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hl,inward_count_increment hp (by linarith) he'] with x hx hu
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (hx.and (hu.and ((ht.eventually (eventually_ge_atTop (floorI L))).and
      (eventually_gt_atTop 0))))
  filter_upwards [eventually_ge_atTop ((2:ℕ)^a)] with n hn
  obtain ⟨v,hv,hn₁,hn₂⟩ := degree_in_window (pow_right_strictMono₀ (by norm_num : (1:ℕ) < 2)) hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha v hv
  rw [pow_succ'] at hn₂
  let K := (2:ℕ)^v
  have hk : 1 < K := one_lt_pow₀ (by norm_num) h₄.ne'
  have hk' : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  have hlog' : 0 < Real.log n := Real.log_pos (by exact_mod_cast hk.trans_le hn₁)
  have ht' : Real.log (2*(K:ℝ)) = Real.log 2 + Real.log K :=
    Real.log_mul (by norm_num) hk'.ne'
  have h₅ : Real.log (n:ℝ) ≤ Real.log 2 + Real.log K := by
    rw [← ht']
    apply Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans (hk.trans_le hn₁)))
    exact_mod_cast hn₂.le
  have h₆ : logStep K ≤ Real.log 2 + Real.log K := by
    rw [← ht',logStep]
    apply Real.log_le_log (by positivity)
    have : (1:ℝ) < K := by exact_mod_cast hk
    linarith
  have h₇ : floorI L * Real.log 2 ≤ ε/2 * Real.log K := by
    unfold K
    push_cast
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (Real.log_pos (by norm_num)).le
  have hr := (abs_le.mp (h₂ n hn₁ hn₂.le)).1
  change floorI L - ε/4 ≤ inner x K at h₁
  rw [inner,normalizedRootCount,le_div_iff₀ hlog] at h₁
  rw [inner,normalizedRootCount,le_div_iff₀ hlog']
  change -(ε/4*logStep K) ≤ _ - (realRootCount (kacPolynomial x K) (Icc (-1) 1):ℝ) at hr
  linarith only [h₁,hr,h₇,mul_le_mul_of_nonneg_left h₅ hpos.le,
    mul_le_mul_of_nonneg_left h₆ he'.le,mul_pos he (Real.log_pos (by norm_num : (1:ℝ)<2))]

theorem inward_strict_lower {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) :
    ∀ᵐ x ∂iidCoefficientMeasure (inwardLaw m b), ∀ᶠ n in atTop,
      1/π + 0.03*rho L ≤ normalizedRootCount x univ n := by
  have hs := (inward_separation (L := L) (by linarith)).1
  filter_upwards [inward_all_lower hp hL (sub_pos.mpr hs)] with x hx
  filter_upwards [hx] with n hn
  rw [normalizedRootCount_inner_add_exterior]
  unfold inner at hn
  linarith only [hn,normalizedRootCount_nonneg x {y | 1 < |y|} n]

theorem example_two_of_chernoff
    (h : ∀ᶠ L : ℝ in atTop, ∀ m b, InwardParameters L m b →
      InwardChernoff L (inwardLaw m b)) : ExampleTwo := by
  apply example_two_of_two_estimates
  filter_upwards [h,eventually_ge_atTop ((10:ℝ)^12)] with L hc hL
  exact fun m b hp => ⟨hc m b hp,inward_dyadic_lower hp hL⟩

end KacChapterSeven
