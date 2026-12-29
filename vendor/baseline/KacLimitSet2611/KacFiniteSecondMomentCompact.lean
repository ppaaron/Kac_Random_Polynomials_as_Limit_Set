import KacLimitSet2611.KacSymmetricRootCounts
import KacLimitSet2611.GaussianComplexSeries
import KacLimitSet2611.KacPowerInnerAndEndpoints

/-! Fixed compact subintervals of (-1,1) are negligible under a second
moment. This proves the iid compact contribution in Do's inner-law decomposition. -/
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_iidCoefficient_linear_envelope_of_secondMoment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsq : (∫ x : ℝ, x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, |ξ n| ≤ A*((n:ℝ)+1) := by
  let μ := iidCoefficientMeasure ν
  let E (n : ℕ) := {ξ : ℕ → ℝ | (n:ℝ)+1 < |ξ n|}
  have hE (n : ℕ) : μ.real (E n) ≤ (((n:ℝ)+1)^2)⁻¹ := by
    let T := (n:ℝ)+1
    let f := fun ξ : ℕ → ℝ => (ξ n)^2
    have hf : Measurable f := (measurable_pi_apply n).pow_const _
    have hsq' : (∫ ξ, f ξ ∂μ)=1 :=
      ((iidCoefficient_hasLaw ν n).integral_comp
        ((measurable_id.pow_const (2:ℕ)).aestronglyMeasurable)).trans hsq
    have hfInt : Integrable f μ := (memLp_two_of_second_moment_one
      (measurable_pi_apply n) hsq').integrable_sq
    have hT : 0 < T := by dsimp [T]; positivity
    have hsub : E n ⊆ {ξ | T^2 ≤ f ξ} := by
      intro ξ hξ
      have hb : T ≤ |ξ n| := le_of_lt hξ
      exact (pow_le_pow_left₀ hT.le hb 2).trans_eq (sq_abs _)
    have hBound := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ξ : ℕ → ℝ => sq_nonneg (ξ n)) hfInt (T^2)
    rw [hsq'] at hBound
    apply (measureReal_mono hsub).trans
    rw [← one_div]
    apply (le_div_iff₀ (sq_pos_of_pos hT)).2
    simpa only [mul_comm (T^2)] using hBound
  have hs : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    have hz := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
    have he (n : ℕ) : ((n:ℝ)+1)^(-2:ℝ) = (((n:ℝ)+1)^2)⁻¹ := by
      rw [show (-2:ℝ)= -(2:ℝ) by rfl, Real.rpow_neg (by positivity), Real.rpow_two]
    simpa only [Nat.cast_add,Nat.cast_one,he] using hz
  have hSum : Summable (fun n => μ.real (E n)) :=
    hs.of_nonneg_of_le (fun _ => measureReal_nonneg) hE
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hSum] with ξ hξ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hξ
  let A := 1+∑ j ∈ Finset.range N, |ξ j|
  have hS : 0 ≤ ∑ j ∈ Finset.range N, |ξ j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  refine ⟨A,zero_le_one.trans hA,?_⟩
  intro n
  by_cases hn : n < N
  · have h := Finset.single_le_sum (f:=fun j => |ξ j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
    have h₁ : |ξ n| ≤ A := h.trans (by dsimp [A]; linarith)
    exact h₁.trans (le_mul_of_one_le_right (zero_le_one.trans hA) (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  · have h : |ξ n| ≤ (n:ℝ)+1 := le_of_not_gt (hN n (le_of_not_gt hn))
    exact h.trans (le_mul_of_one_le_left (by positivity) hA)

private theorem kacEval_dilate (ξ : ℕ → ℝ) (s : ℝ) (n : ℕ) (x : ℝ) :
    kacEval (fun j => ξ j*s^j) n x = kacEval ξ n (s*x) := by
  unfold kacEval
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,mul_assoc]

/-- A pathwise linear coefficient envelope suffices for the symmetric fixed compact window. -/
theorem tendsto_kac_compact_normalizedRootCount_of_linear_envelope
    {ξ : ℕ → ℝ} (hne : ∃ j, ξ j ≠ 0) {A r : ℝ} (hA : 0 ≤ A)
    (hcoeff : ∀ n : ℕ, |ξ n| ≤ A*((n:ℝ)+1)) (hr : 0 < r) (hr₁ : r < 1) :
    Tendsto (normalizedRootCount ξ (Icc (-r) r)) atTop (𝓝 0) := by
  let s := (r+1)/2
  have hrs : r < s := by dsimp [s]; linarith
  have hs₀ : 0 < s := hr.trans hrs
  have hs₁ : s < 1 := by dsimp [s]; linarith
  let η := fun j : ℕ => ξ j*s^j
  obtain ⟨j,hj⟩ := hne
  have hη : η j ≠ 0 := mul_ne_zero hj (pow_ne_zero _ hs₀.ne')
  let u := r/s
  have hu : 0 < u := div_pos hr hs₀
  have hu₁ : u < 1 := (div_lt_one hs₀).mpr hrs
  let B := max 1 (∑' n : ℕ, A*(((n:ℝ)+1)*s^n))
  have hB : 1 ≤ B := le_max_left _ _
  have hS := (summable_nat_add_one_mul_geometric hs₀.le hs₁).mul_left A
  have hb (n : ℕ) : |η n|≤B := calc
    |η n| = |ξ n| * s^n := by simp only [η,abs_mul,abs_of_nonneg (pow_nonneg hs₀.le _)]
    _ ≤ A*(((n:ℝ)+1)*s^n) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcoeff n) (pow_nonneg hs₀.le _)
    _ ≤ _ := (hS.le_tsum n (fun _ _ => by positivity)).trans (le_max_right _ _)
  have hBcoeff : ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |η k| ≤ B*Real.log ((n:ℝ)+1) := by
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn
    intro k _
    have hlog : 1 ≤ Real.log ((n:ℝ)+1) := by
      have hn₀ : n ≠ 0 := by
        rintro rfl
        norm_num at hn
      exact hn.trans (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)) (by linarith))
    exact (hb k).trans (le_mul_of_one_le_right (zero_le_one.trans hB) hlog)
  have hLimit := tendsto_forward_compactCount_div_log_zero ⟨j,hη⟩ (zero_lt_one.trans_le hB) hBcoeff hu hu₁
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop j] with n hn
  change normalizedRootCount η (Icc (-u) u) n = normalizedRootCount ξ (Icc (-r) r) n
  have hrP := kacPolynomial_ne_zero ⟨j,hn,hj⟩
  have hηP := kacPolynomial_ne_zero ⟨j,hn,hη⟩
  unfold normalizedRootCount
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hrP,
    realRootCount_eq_ncard_kacEval_of_ne_zero hηP]
  have hMap : (fun x : ℝ => s*x) '' {x | x ∈ Icc (-u) u ∧ kacEval η n x=0} =
      {x | x ∈ Icc (-r) r ∧ kacEval ξ n x=0} := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      have hMul : s*u=r := by dsimp [u]; field_simp
      refine ⟨⟨?_,?_⟩,(kacEval_dilate ξ s n y).symm.trans hz⟩
      · simpa only [mul_neg,hMul] using mul_le_mul_of_nonneg_left hy.1 hs₀.le
      · simpa only [hMul] using mul_le_mul_of_nonneg_left hy.2 hs₀.le
    · rintro ⟨hx,hz⟩
      have hxEq : s*(x/s)=x := by field_simp
      refine ⟨x/s,⟨⟨?_,?_⟩,?_⟩,hxEq⟩
      · simpa only [u,neg_div] using div_le_div_of_nonneg_right hx.1 hs₀.le
      · exact div_le_div_of_nonneg_right hx.2 hs₀.le
      · rw [show kacEval η n (x/s)=_ from kacEval_dilate ξ s n (x/s),hxEq]
        exact hz
  rw [← hMap,ncard_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hs₀.ne' h)]

/-- The compact part of the weak-moment iid inner strong law. -/
theorem iidKac_ae_compact_normalizedRootCount_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsq : (∫ x : ℝ, x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (normalizedRootCount ξ (Icc (-r) r)) atTop (𝓝 0) := by
  filter_upwards [ae_iidCoefficient_exists_ne_zero_of_secondMoment hsq,
    ae_iidCoefficient_linear_envelope_of_secondMoment hsq] with ξ hne hEnv
  obtain ⟨A,hA,hw⟩ := hEnv
  exact fun r hr hr₁ => tendsto_kac_compact_normalizedRootCount_of_linear_envelope hne hA hw hr hr₁

end KacLimitSet2611

