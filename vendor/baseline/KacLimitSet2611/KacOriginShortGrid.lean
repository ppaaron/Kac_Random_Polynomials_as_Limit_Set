import KacLimitSet2611.KacDerivativePeakEntropy
import KacLimitSet2611.KacLogDerivativeEnvelope
import KacLimitSet2611.IntervalDerivativeGrid

/-! A short logarithmic interval admits a polynomial-size sampling grid
for the high derivative. The pointwise exponential tail is uniform on it. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem kacLogDerivativeEnvelope_succ_le {t : ℝ} (ht : 0 < t) {q : ℕ} (hq : 0 < q) :
    kacLogDerivativeEnvelope t (q+1)≤(2*((q:ℝ)+1)/t)*kacLogDerivativeEnvelope t q := by
  have hP := kacLogDerivativePeak_succ_le q hq
  have hq' : 1≤(q:ℝ) := by exact_mod_cast hq
  have hR : Real.sqrt (8*((q:ℝ)+1)/t)≤2*Real.sqrt (8*(q:ℝ)/t) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ht.le
    nlinarith only [hq']
  unfold kacLogDerivativeEnvelope
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  refine (div_le_div_of_nonneg_right (mul_le_mul hR hP (kacLogDerivativePeak_pos _).le
    (by positivity)) (by positivity)).trans_eq ?_
  field_simp [ht.ne']

theorem abs_kacLogDerivative_le_on_short_interval_of_grid
    (ξ : ℕ → ℝ) (n : ℕ) {h : ℕ} (hh : 0 < h) (hhn : h≤n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t≤1)
    (hξ : ∀ i≤n, |ξ i|≤((n:ℝ)+1))
    (hG : ∀ j : Fin ((n+1)^4+1),
      |iteratedDeriv h (kacLogCoordinateEval ξ n) (intervalSampleGrid t (t+t/64) j)| ≤
        kacLogDerivativeEnvelope t h*Real.exp ((h:ℝ)/4))
    (u : ℝ) (hu : u∈Icc t (t+t/64)) :
    |iteratedDeriv h (kacLogCoordinateEval ξ n) u|≤
      2*kacLogDerivativeEnvelope t h*Real.exp ((h:ℝ)/4) := by
  let N := (n:ℝ)+1
  let K := (n+1)^4
  let E := kacLogDerivativeEnvelope t h
  let D := Real.sqrt N*N*kacLogDerivativeEnvelope t (h+1)
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1≤N := by have h := Nat.cast_nonneg (α:=ℝ) n; dsimp [N]; linarith
  have hK : 0<K := by unfold K; positivity
  have hE : 0<E := kacLogDerivativeEnvelope_pos ht hh
  have hD₀ : 0≤D := by
    have hp := kacLogDerivativeEnvelope_pos ht (Nat.succ_pos h)
    unfold D
    positivity
  have hstep : t < t+t/64 := by linarith only [ht]
  have hR := abs_le_on_Icc_of_intervalSampleGrid hK hstep
    (fun v _ => hasDerivAt_iteratedDeriv_kacLogCoordinateEval ξ n h v) hD₀
    (fun v hv => abs_iteratedDeriv_le_of_coefficient_cap ξ n (Nat.succ_pos h)
      ht ht₁ hv.1 hN.le hξ) hG u hu
  have hSqrt : Real.sqrt N≤N := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hN.le).mp
    rw [Real.sq_sqrt hN.le]
    nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN₁)]
  have hhN : (h:ℝ)+1≤N := add_le_add_left (Nat.cast_le.mpr hhn) _
  have hB : D≤(2*N^3/t)*E := by
    have h₁ : Real.sqrt N*N ≤ N^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hSqrt hN.le
    have h₂ : kacLogDerivativeEnvelope t (h+1) ≤ (2*N/t)*E := by
      refine (kacLogDerivativeEnvelope_succ_le ht hh).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhN (by norm_num)) ht.le) hE.le
    unfold D
    apply (mul_le_mul h₁ h₂ (kacLogDerivativeEnvelope_pos ht (Nat.succ_pos h)).le (sq_nonneg _)).trans_eq
    ring
  have hK' : (K:ℝ)=N^4 := by simp only [K,N,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hErr : D*((t+t/64-t)/(K:ℝ))≤E := by
    rw [show t+t/64-t=t/64 by ring,hK']
    refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans ?_
    have h₁ : ((2*N^3/t)*E)*(t/64/N^4)=E/(32*N) := by
      field_simp [ht.ne',hN.ne']
      ring
    rw [h₁]
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁₂ : 1≤32*N := by linarith only [hN₁]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁₂ hE.le
  have hExp : 1≤Real.exp ((h:ℝ)/4) := Real.one_le_exp (by positivity)
  change |iteratedDeriv h (kacLogCoordinateEval ξ n) u|≤_
  refine hR.trans ?_
  change E*Real.exp ((h:ℝ)/4)+D*((t+t/64-t)/(K:ℝ))≤2*E*Real.exp ((h:ℝ)/4)
  linarith only [hErr,mul_le_mul_of_nonneg_left hExp hE.le]

theorem measureReal_kacLogDerivative_short_grid_failure_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hi : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    {A a : ℝ} (hA : 0≤A) (ha : 0 < a)
    (hf : ∀ i τ, |τ|≤a → Integrable (fun ω => Real.exp (τ*ξ i ω)) μ ∧
      mgf (ξ i) μ τ≤Real.exp (A*τ^2))
    {t : ℝ} (ht : 0 < t) (ht₁ : t≤1) (n : ℕ) {h : ℕ} (hh : 0 < h) :
    μ.real {ω | ∃ j : Fin ((n+1)^4+1),
      kacLogDerivativeEnvelope t h*Real.exp ((h:ℝ)/4) <
        |iteratedDeriv h (kacLogCoordinateEval (fun i => ξ i ω) n) (intervalSampleGrid t (t+t/64) j)|} ≤
      (((n:ℝ)+1)^4+1)*(2*Real.exp (A*a^2))*Real.exp (-(a*Real.exp ((h:ℝ)/4))) := by
  let E (j : Fin ((n+1)^4+1)) :=
    {ω | kacLogDerivativeEnvelope t h*Real.exp ((h:ℝ)/4) ≤
      |iteratedDeriv h (kacLogCoordinateEval (fun i => ξ i ω) n) (intervalSampleGrid t (t+t/64) j)|}
  have hsub : {ω | ∃ j : Fin ((n+1)^4+1),
      kacLogDerivativeEnvelope t h*Real.exp ((h:ℝ)/4) <
        |iteratedDeriv h (kacLogCoordinateEval (fun i => ξ i ω) n) (intervalSampleGrid t (t+t/64) j)|}
      ⊆ ⋃ j,E j := by
    intro ω hω
    obtain ⟨j,hj⟩ := hω
    exact mem_iUnion.mpr ⟨j,hj.le⟩
  have hE (j : Fin ((n+1)^4+1)) :
      μ.real (E j)≤(2*Real.exp (A*a^2))*Real.exp (-(a*Real.exp ((h:ℝ)/4))) :=
    measureReal_abs_logDerivative_ge_envelope_mul hi hm hA ha hf ht ht₁
      (intervalSampleGrid_mem (by positivity) (by linarith only [ht]) j).1 n hh _
  calc
    _ ≤ μ.real (⋃ j,E j) := measureReal_mono hsub
    _ ≤ ∑ j,μ.real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin ((n+1)^4+1),(2*Real.exp (A*a^2))*Real.exp (-(a*Real.exp ((h:ℝ)/4))) :=
      Finset.sum_le_sum (fun j _ => hE j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_pow,Nat.cast_one]; ring

end KacLimitSet2611

