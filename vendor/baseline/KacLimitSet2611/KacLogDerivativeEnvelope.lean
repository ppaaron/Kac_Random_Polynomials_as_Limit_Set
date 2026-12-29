import KacLimitSet2611.KacLogDerivativeRolle
import KacLimitSet2611.KacLogJetScaleBounds
import KacLimitSet2611.FiniteWeightedExponentialBound

/-! Uniform pointwise tails and deterministic bounds for the high-order
logarithmic derivatives. The base t fixes a deterministic normalizer. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def kacLogDerivativeEnvelope (t : ℝ) (q : ℕ) : ℝ :=
  Real.sqrt (8*(q:ℝ)/t)*kacLogDerivativePeak q/t^q

theorem kacLogDerivativeEnvelope_pos {t : ℝ} (ht : 0 < t) {q : ℕ} (hq : 0 < q) :
    0<kacLogDerivativeEnvelope t q := by
  have h := kacLogDerivativePeak_pos q
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  unfold kacLogDerivativeEnvelope
  positivity

theorem sum_sq_logDerivativeWeight_le_envelope {t u : ℝ} (ht : 0 < t) (ht₁ : t≤1) (hu : t≤u)
    {q : ℕ} (hq : 0 < q) (D : Finset ℕ) :
    ∑ i∈D,(kacLogDerivativeWeight u q i)^2 ≤ (kacLogDerivativeEnvelope t q)^2 := by
  have h := pow_mul_kacLogDerivativeScale_le_sqrt_peak ht ht₁ hq D
  have he : kacLogDerivativeScale D t q≤kacLogDerivativeEnvelope t q := by
    apply (le_div_iff₀ (pow_pos ht _)).mpr
    simpa only [mul_comm (t^q)] using h
  have h0 : 0≤kacLogDerivativeScale D t q := Real.sqrt_nonneg _
  have hSquare := pow_le_pow_left₀ h0 he 2
  rw [kacLogDerivativeScale,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hSquare
  refine (Finset.sum_le_sum ?_).trans hSquare
  intro i _
  have hNeg : -u*(i:ℝ)≤ -t*(i:ℝ) := mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg _)
  have hWt : kacLogDerivativeWeight u q i ≤ kacLogDerivativeWeight t q i := by
    unfold kacLogDerivativeWeight
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNeg) (by positivity)
  exact pow_le_pow_left₀ (by unfold kacLogDerivativeWeight; positivity) hWt 2

theorem measureReal_abs_logDerivative_ge_envelope_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hi : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    {A a : ℝ} (hA : 0≤A) (ha : 0<a)
    (hf : ∀ i τ, |τ|≤a → Integrable (fun ω => Real.exp (τ*ξ i ω)) μ ∧
      mgf (ξ i) μ τ≤Real.exp (A*τ^2))
    {t u : ℝ} (ht : 0 < t) (ht₁ : t≤1) (hu : t≤u) (n : ℕ) {q : ℕ} (hq : 0 < q)
    (M : ℝ) :
    μ.real {ω | kacLogDerivativeEnvelope t q*M≤
      |iteratedDeriv q (kacLogCoordinateEval (fun i => ξ i ω) n) u|} ≤
      (2*Real.exp (A*a^2))*Real.exp (-(a*M)) := by
  let E := kacLogDerivativeEnvelope t q
  let w (i : ℕ) := ((-1:ℝ)^q*kacLogDerivativeWeight u q i)/E
  let S := Finset.range (n+1)
  have hE : 0 < E := kacLogDerivativeEnvelope_pos ht hq
  have hSign : ((-1:ℝ)^q)^2=1 := by
    rw [←pow_mul,mul_comm q 2,pow_mul]
    norm_num
  have hw : (∑ i∈S,(w i)^2)≤(1:ℝ)^2 := by
    simp only [w,div_pow,mul_pow,hSign,one_mul,
      ←Finset.sum_div,one_pow]
    exact (div_le_one (pow_pos hE _)).mpr
      (sum_sq_logDerivativeWeight_le_envelope ht ht₁ hu hq S)
  have hh := weightedSum_abs_exp_integral_le hi hm hA (show 0≤(1:ℝ) by norm_num) ha.le hf S w hw
    (show a*(1:ℝ)≤a by simp)
  have htmp := measureReal_abs_ge_le_exp_of_integral_abs_exp (M:=M) ha.le hh.1 hh.2
  have he (ω : Ω) : (∑ i∈S,w i*ξ i ω) =
      iteratedDeriv q (kacLogCoordinateEval (fun i => ξ i ω) n) u/E := by
    rw [iteratedDeriv_kacLogCoordinateEval]
    have e (i : ℕ) : w i*ξ i ω=
        ((-1:ℝ)^q*(ξ i ω*kacLogDerivativeWeight u q i))/E := by unfold w; ring
    simp only [S,e,←Finset.mul_sum,←Finset.sum_div]
  have hSets : {ω | E*M≤|iteratedDeriv q (kacLogCoordinateEval (fun i => ξ i ω) n) u|} =
      {ω | M≤|∑ i∈S,w i*ξ i ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq,he,abs_div,abs_of_pos hE]
    rw [le_div_iff₀ hE,mul_comm M E]
  change μ.real {ω | E*M≤|iteratedDeriv q (kacLogCoordinateEval (fun i => ξ i ω) n) u|} ≤ _
  rw [hSets]
  simpa only [one_pow,mul_one] using htmp

theorem abs_iteratedDeriv_le_of_coefficient_cap
    (ξ : ℕ → ℝ) (n : ℕ) {q : ℕ} (hq : 0 < q)
    {t u C : ℝ} (ht : 0 < t) (ht₁ : t≤1) (hu : t≤u) (hC : 0≤C)
    (hξ : ∀ i≤n, |ξ i|≤C) :
    |iteratedDeriv q (kacLogCoordinateEval ξ n) u|≤
      Real.sqrt ((n:ℝ)+1)*C*kacLogDerivativeEnvelope t q := by
  let S := Finset.range (n+1)
  let E := kacLogDerivativeEnvelope t q
  have hE := kacLogDerivativeEnvelope_pos ht hq
  have hξ' : ∑ i∈S, |ξ i|^2≤((n:ℝ)+1)*C^2 := by
    calc
      _ ≤ ∑ _i∈S,C^2 := Finset.sum_le_sum (fun i hi =>
        pow_le_pow_left₀ (abs_nonneg _) (hξ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) 2)
      _ = _ := by simp [S,Nat.cast_succ]
  have hWeight (i : ℕ) : 0≤kacLogDerivativeWeight u q i := by unfold kacLogDerivativeWeight; positivity
  rw [iteratedDeriv_kacLogCoordinateEval]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,abs_of_nonneg (hWeight _)]
  change (∑ i∈S,|ξ i| *kacLogDerivativeWeight u q i)≤Real.sqrt ((n:ℝ)+1)*C*E
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hWeight _)))
    (by positivity)).mp
  calc
    _ ≤ (∑ i∈S,|ξ i|^2)*(∑ i∈S,(kacLogDerivativeWeight u q i)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (((n:ℝ)+1)*C^2)*E^2 := mul_le_mul hξ'
      (sum_sq_logDerivativeWeight_le_envelope ht ht₁ hu hq S)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = (Real.sqrt ((n:ℝ)+1)*C*E)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]

end KacLimitSet2611

