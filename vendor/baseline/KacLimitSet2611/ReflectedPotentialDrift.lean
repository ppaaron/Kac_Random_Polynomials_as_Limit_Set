import KacLimitSet2611.ReflectedPotentialExpansion
import KacLimitSet2611.ReflectedPotentialMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Strictly negative radial drift outside a bounded region for centered
isotropic noise with a moment of order \(2+\gamma\). -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacLimitSet2611

private theorem radial_drift_algebra {Q κ a γ C M : ℝ} (hQ : 0 < Q) :
    (1+Q^(-a)*a)/Q*(2*κ) - 2*(1+Q^(-a)*a*(a+1))/Q^2*(κ*(Q-1)) +
      (C/Q^(1+γ/2))*M =
    Q^(-1-a)*(2*κ*(Q^(a-1)+a*(a+1)*Q^(-1:ℝ)-a^2)+C*M*Q^(a-γ/2)) := by
  have h1 : Q^(-1-a)*Q^(a-1) = 1/Q^2 := by
    rw [← Real.rpow_add hQ,show -1-a+(a-1)=(-(2:ℝ)) by ring,
      Real.rpow_neg hQ.le,Real.rpow_two,one_div]
  have h2 : Q^(-1-a)*Q^(-1:ℝ) = Q^(-a)/Q^2 := calc
    _ = Q^(-a)*Q^(-2:ℝ) := by
      simp only [← Real.rpow_add hQ]
      congr 1
      ring
    _ = _ := by rw [Real.rpow_neg hQ.le (2:ℝ),Real.rpow_two,div_eq_mul_inv]
  have h3 : Q^(-1-a) = Q^(-a)/Q := calc
    _ = Q^(-a)*Q^(-1:ℝ) := by
      rw [← Real.rpow_add hQ]
      congr 1
      ring
    _ = _ := by rw [Real.rpow_neg hQ.le (1:ℝ),Real.rpow_one,div_eq_mul_inv]
  have h4 : Q^(-1-a)*Q^(a-γ/2) = 1/Q^(1+γ/2) := by
    rw [← Real.rpow_add hQ,show -1-a+(a-γ/2)=-(1+γ/2) by ring,
      Real.rpow_neg hQ.le,one_div]
  calc
    _ = (2*κ)*(1/Q^2+a*(a+1)*(Q^(-a)/Q^2)-a^2*(Q^(-a)/Q)) +
        C*M*(1/Q^(1+γ/2)) := by
      field_simp [hQ.ne', (Real.rpow_pos_of_pos hQ _).ne']
      ring
    _ = _ := by rw [← h1,← h2,← h3,← h4]; ring

/-- A single potential and threshold work for every state for a fixed noise law. -/
theorem exists_lindleyPotential_nonpos_drift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ × ℝ}
    (hZ : MemLp Z 2 μ) {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hmean1 : (∫ ω, (Z ω).1 ∂μ) = 0) (hmean2 : (∫ ω, (Z ω).2 ∂μ) = 0)
    (hvar1 : (∫ ω, (Z ω).1^2 ∂μ) = κ) (hvar2 : (∫ ω, (Z ω).2^2 ∂μ) = κ)
    (hmix : (∫ ω, (Z ω).1*(Z ω).2 ∂μ) = 0)
    (hHigher : Integrable (fun ω => (Real.sqrt (pairSqLength (Z ω)))^(2+γ)) μ) :
    ∃ a R : ℝ, 0 < a ∧ 0 ≤ R ∧ ∀ w, R < lindleyPotential a w →
      (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z ω)) ∂μ) ≤ lindleyPotential a w := by
  let a := γ/4
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : 0 < 1-a := by dsimp [a]; linarith
  have ha₂ : 0 < γ/2-a := by dsimp [a]; linarith
  obtain ⟨C,_,hStep⟩ := lindleyPotential_step_le_quadratic ha.le hγ hγ₁
  let M := ∫ ω, (Real.sqrt (pairSqLength (Z ω)))^(2+γ) ∂μ
  let f : ℝ → ℝ := fun q =>
    2*κ*(q^(a-1)+a*(a+1)*q^(-1:ℝ)-a^2)+C*M*q^(a-γ/2)
  have hlim1 : Tendsto (fun q : ℝ => q^(a-1)) atTop (𝓝 0) := by
    rw [show a-1=-(1-a) by ring]
    exact tendsto_rpow_neg_atTop ha₁
  have hlim2 := tendsto_rpow_neg_atTop (show 0 < (1:ℝ) by norm_num)
  have hlim3 : Tendsto (fun q : ℝ => q^(a-γ/2)) atTop (𝓝 0) := by
    rw [show a-γ/2=-(γ/2-a) by ring]
    exact tendsto_rpow_neg_atTop ha₂
  have hlim : Tendsto f atTop (𝓝 (-(2*κ*a^2))) := by
    have h := (((hlim1.add (hlim2.const_mul (a*(a+1)))).sub_const (a^2)).const_mul
      (2*κ)).add (hlim3.const_mul (C*M))
    simpa [f, mul_neg] using h
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 0 (by
    have : 0 < 2*κ*a^2 := by positivity
    linarith))
  refine ⟨a,max 0 R,ha,le_max_left _ _,?_⟩
  intro w hw
  let Q := lindleyRadius w
  let c := Q^(-a)
  have hQ : 0 < Q := lindleyRadius_pos w
  have hQbound : R ≤ Q :=
    (le_max_right (0:ℝ) R).trans (hw.le.trans (lindleyPotential_le_radius a w))
  obtain ⟨hiD,hiS,hiDsq,hmD,hmS,hmDsq⟩ :=
    isotropic_moment_expansion hZ κ hmean1 hmean2 hvar1 hvar2 hmix w
  let B : Ω → ℝ := fun ω => -2*pairDot w (Z ω)+pairSqLength (Z ω)
  have hiB : Integrable B μ := (hiD.const_mul (-2)).add hiS
  have hmB : (∫ ω, B ω ∂μ) = 2*κ := by
    dsimp [B]
    rw [integral_add (hiD.const_mul (-2)) hiS,integral_const_mul,hmD,hmS]
    ring
  have hiV := integrable_lindleyPotential (memLp_reflectedNoiseStep (memLp_const w) hZ) ha.le
  let b : ℝ := (1+c*a)/Q
  let d : ℝ := 2*(1+c*a*(a+1))/Q^2
  let e : ℝ := C/Q^(1+γ/2)
  have hbound := integral_mono (hiV.sub (integrable_const (lindleyPotential a w)))
    (((hiB.const_mul b).sub (hiDsq.const_mul d)).add (hHigher.const_mul e))
    (fun ω => hStep w (Z ω))
  change (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z ω))-lindleyPotential a w ∂μ) ≤
    ∫ ω, (b*B ω-d*(pairDot w (Z ω))^2)+e*(Real.sqrt (pairSqLength (Z ω)))^(2+γ) ∂μ at hbound
  have hiSub : Integrable (fun ω => b*B ω-d*(pairDot w (Z ω))^2) μ :=
    (hiB.const_mul b).sub (hiDsq.const_mul d)
  rw [integral_sub hiV (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add hiSub (hHigher.const_mul e),
    integral_sub (hiB.const_mul b) (hiDsq.const_mul d),integral_const_mul,
    integral_const_mul,integral_const_mul,hmB,hmDsq] at hbound
  change _ ≤ b*(2*κ)-d*(κ*pairSqLength w)+e*M at hbound
  have hsq : pairSqLength w = Q-1 := by dsimp [Q,lindleyRadius]; ring
  have hbound' : (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z ω)) ∂μ) -
      lindleyPotential a w ≤ Q^(-1-a)*f Q := by
    dsimp [b,d,e,c] at hbound
    rw [hsq] at hbound
    exact hbound.trans_eq (radial_drift_algebra hQ)
  exact sub_nonpos.mp (hbound'.trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hQ.le _) (hR Q hQbound).le))

end KacLimitSet2611

