import KacLimitSet2611.QuadraticCouplingMomentBound
import Mathlib

/-! On the exceptional set of a quantile comparison only the reference
variable needs tail control. The exact equality of the second moments
cancels the squared term of the other variable. -/
open MeasureTheory Set

namespace KacLimitSet2611

theorem quadratic_coupling_le_of_equal_unit_second_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hX₂ : (∫ ω, (X ω)^2 ∂μ)=1) (hY₂ : (∫ ω, (Y ω)^2 ∂μ)=1)
    {E : Set Ω} (hE : MeasurableSet E) {e t : ℝ}
    (he : 0 ≤ e) (ht : 0 < t) (hGood : ∀ ω ∉ E, |X ω-Y ω| ≤ e) :
    (∫ ω, (X ω-Y ω)^2 ∂μ) ≤
      2*e+t+(2+t⁻¹)*(∫ ω in E, (Y ω)^2 ∂μ) := by
  let F := fun ω => ((X ω-Y ω)^2 - (X ω)^2)+(Y ω)^2
  have hY₁ : Integrable (fun ω => |Y ω|) μ := (hY.integrable (by norm_num)).abs
  have hm : (∫ ω, |Y ω| ∂μ) ≤ 1 := by
    have hi : Integrable (fun ω => ((Y ω)^2+1)/2) μ :=
      (hY.integrable_sq.add (integrable_const _)).div_const _
    have hb := integral_mono hY₁ hi (fun ω => by
      nlinarith only [sq_nonneg (|Y ω|-1), sq_abs (Y ω)])
    rw [integral_div, integral_add hY.integrable_sq (integrable_const _),hY₂,
      integral_const,probReal_univ,one_smul] at hb
    norm_num at hb
    exact hb
  have hSq : Integrable (fun ω => (X ω-Y ω)^2) μ := (hX.sub hY).integrable_sq
  have hFX : Integrable (fun ω => (X ω-Y ω)^2-(X ω)^2) μ := hSq.sub hX.integrable_sq
  have hF : Integrable F μ := hFX.add hY.integrable_sq
  let G : Ω → ℝ := E.indicator (fun ω => (Y ω)^2)
  have hG : Integrable G μ := hY.integrable_sq.indicator hE
  have hTerm : Integrable (fun ω => 2*e*|Y ω|+t*(X ω)^2) μ :=
    (hY₁.const_mul _).add (hX.integrable_sq.const_mul _)
  have hg : Integrable (fun ω => 2*e*|Y ω|+t*(X ω)^2+(2+t⁻¹)*G ω) μ :=
    hTerm.add (hG.const_mul _)
  have hpoint (ω : Ω) : F ω ≤ 2*e*|Y ω|+t*(X ω)^2+(2+t⁻¹)*G ω := by
    by_cases hω : ω ∈ E
    · have hy : 0 ≤ t*(X ω)^2 + t⁻¹*(Y ω)^2+2*X ω*Y ω := by
        apply nonneg_of_mul_nonneg_left _ ht
        have hEq : t*(t*(X ω)^2 + t⁻¹*(Y ω)^2+2*X ω*Y ω)=(t*X ω+Y ω)^2 := by
          field_simp [ht.ne']
          ring
        rw [mul_comm _ t,hEq]
        exact sq_nonneg _
      simp only [F,G,Set.indicator_of_mem hω]
      nlinarith only [hy, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) he) (abs_nonneg (Y ω))]
    · have h := mul_le_mul_of_nonneg_right (hGood ω hω) (abs_nonneg (Y ω))
      rw [← abs_mul] at h
      simp only [F,G,Set.indicator_of_notMem hω,mul_zero,add_zero]
      nlinarith only [(neg_le_neg h).trans (neg_abs_le ((X ω-Y ω)*Y ω)),
        mul_nonneg ht.le (sq_nonneg (X ω))]
  have h := integral_mono hF hg hpoint
  rw [integral_add hTerm (hG.const_mul (2+t⁻¹)), integral_const_mul,
    integral_add (hY₁.const_mul (2*e)) (hX.integrable_sq.const_mul t),
    integral_const_mul,integral_const_mul,hX₂,mul_one] at h
  have hF' : (∫ ω,F ω ∂μ) = (∫ ω,(X ω-Y ω)^2 ∂μ) := by
    unfold F
    rw [integral_add hFX hY.integrable_sq,integral_sub hSq hX.integrable_sq,hX₂,hY₂,sub_add_cancel]
  rw [hF', show (∫ ω,G ω ∂μ)=(∫ ω in E,(Y ω)^2 ∂μ) from integral_indicator hE] at h
  have he' := (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*e from mul_nonneg (by norm_num) he)).trans_eq (mul_one _)
  exact h.trans (add_le_add_left (add_le_add_left he' _) _)

/-- A fourth moment of the reference law bounds its exceptional second moment. -/
theorem setIntegral_sq_le_of_fourth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₄ : Integrable (fun ω => (Y ω)^4) μ)
    {E : Set Ω} (hE : MeasurableSet E) {M : ℝ} (hM : 0 < M) :
    (∫ ω in E, (Y ω)^2 ∂μ) ≤ M^2*μ.real E+(∫ ω,(Y ω)^4 ∂μ)/M^2 := by
  let A := E.indicator Y
  have hA : Measurable A := hY.indicator hE
  have hpow (k : ℕ) (hk : k≠0) : (fun ω => (A ω)^k) = E.indicator (fun ω => (Y ω)^k) := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [A,hω,zero_pow hk]
  have hA₄ : Integrable (fun ω => (A ω)^4) μ := by
    rw [hpow 4 (by decide)]
    exact hY₄.indicator hE
  have hrem : (∫ ω, (A ω)^4 ∂μ) ≤ ∫ ω, (Y ω)^4 ∂μ := by
    apply integral_mono hA₄ hY₄
    intro ω
    by_cases hω : ω∈E
    · simp [A,hω]
    · simp only [A,Set.indicator_of_notMem hω,zero_pow (by decide : (4:ℕ)≠0)]
      positivity
  have h := quadratic_coupling_error_le_of_exception hA measurable_const
    (show Integrable (fun ω => (A ω-(0:ℝ))^4) μ by simpa only [sub_zero] using hA₄)
    E hE hM (e:=0) (fun ω hω => by simp [A,hω])
  rw [show (fun ω => (A ω-(0:ℝ))^2)=(fun ω => (A ω)^2) by simp only [sub_zero],
    hpow 2 (by decide),integral_indicator hE] at h
  simp only [sub_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add] at h
  exact h.trans (add_le_add_right (div_le_div_of_nonneg_right hrem (sq_nonneg _)) _)

end KacLimitSet2611

