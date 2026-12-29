import KacLimitSet2611.GaussianPolynomialSampling
import KacLimitSet2611.GaussianEndpointParameters

/-! A summable simultaneous small-value event in the geometric endpoint
boxes. The number of samples per box is proportional to the number of boxes. -/
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def gaussianEndpointRootThreshold (ε : ℝ) (n : ℕ) : ℕ :=
  ⌈ε*Real.log ((n:ℝ)+1)/((gaussianEndpointLastBox n:ℝ)+1)⌉₊

noncomputable def gaussianEndpointSampleThreshold (ε : ℝ) (n : ℕ) : ℝ :=
  (24*Real.exp 1*Real.log ((n:ℝ)+1))*(1/2:ℝ)^gaussianEndpointRootThreshold ε n

def gaussianEndpointSamplesBad (ε : ℝ) (R n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ j : Fin (gaussianEndpointLastBox n+1),
    {ξ | ∀ i : Fin (gaussianEndpointSamples R n),
      |kacEval ξ n (finiteKacEndpointSample n j (gaussianEndpointSamples R n) i) /
        Real.sqrt ((n:ℝ)+1)| ≤ gaussianEndpointSampleThreshold ε n}

theorem measurableSet_gaussianEndpointSamplesBad (ε : ℝ) (R n : ℕ) :
    MeasurableSet (gaussianEndpointSamplesBad ε R n) := by
  apply MeasurableSet.iUnion
  intro j
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_le _ measurable_const
  apply Measurable.abs
  apply Measurable.div_const
  unfold kacEval
  exact Finset.measurable_sum _ (fun k _ =>
    (show Measurable (fun ξ : ℕ → ℝ => ξ k) from measurable_pi_apply k).mul_const _)

private noncomputable def gaussianEndpointDensityFactor (R n : ℕ) : ℝ :=
  64*gaussianEndpointSpan n*(gaussianEndpointSamples R n:ℝ)*((gaussianEndpointSamples R n:ℝ)+1)

private theorem gaussianEndpoint_singleBox_small_le {n M m h : ℕ} {W a : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hmh : m*h ≤ n+1) (hW : 1 ≤ W)
    (hscale : finiteKacEndpointScale n M = W/((n:ℝ)+1))
    (hs : W/((n:ℝ)+1) ≤ 1) (hsh : (h:ℝ)*(W/((n:ℝ)+1)) ≤ 1/2)
    (hsize : ((n:ℝ)+1)/(8*(m:ℝ)*W) ≤ h) (ha : 0 ≤ a) (j : Fin (M+1)) :
    gaussianCoefficientMeasure.real {ξ | ∀ i : Fin m,
      |kacEval ξ n (finiteKacEndpointSample n j m i)/Real.sqrt ((n:ℝ)+1)|≤a} ≤
      (64*W*(m:ℝ)*((m:ℝ)+1))^(m+m*m)*(2*a)^m := by
  let N := (n:ℝ)+1
  let Y := finiteKacEndpointSample n j m
  let δ := 1/(4*N*((m:ℝ)+1))
  let B := 64*W*(m:ℝ)*((m:ℝ)+1)
  let c := (h:ℝ)/(2*N)
  let d := (h:ℝ)*δ/2
  have hN : 0<N := by unfold N; positivity
  have hm₀ : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : 0<(m:ℝ)+1 := by positivity
  have hh₀ : 0<(h:ℝ) := Nat.cast_pos.mpr hh
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hB : 0<B := by unfold B; positivity
  have hδ : 0<δ := by unfold δ; positivity
  have hδN : δ≤1/N := by
    unfold δ
    apply div_le_div_of_nonneg_left (by norm_num) hN
    nlinarith only [mul_nonneg hN.le (Nat.cast_nonneg (α := ℝ) m),hN.le]
  have hhN : (h:ℝ)≤N := by
    unfold N
    exact_mod_cast (Nat.le_mul_of_pos_left h hm).trans hmh
  have hδh : (h:ℝ)*δ≤1 := calc
    _ ≤ N*(1/N) := mul_le_mul hhN hδN hδ.le hN.le
    _ = 1 := by field_simp [hN.ne']
  have hδ₁ : d≤1 := by unfold d; linarith only [hδh]
  have hy (i : Fin m) : Y i ∈ Icc (1-W/N) 1 := by
    rw [←hscale]
    exact finiteKacEndpointBox_subset n M j (Nat.le_of_lt_succ j.isLt)
      (finiteKacEndpointSample_mem n j m i)
  have hb := gaussianPolynomial_samples_small_le hm hh hmh (div_nonneg hW₀.le hN.le)
    hs hsh hδ hδ₁ ha Y (fun i => hy i) (fun i k h => finiteKacEndpointSample_gap n j m h)
  have hd : B⁻¹ ≤ d := by
    calc
      _ = (N/(8*(m:ℝ)*W))*δ/2 := by unfold B δ; field_simp [hN.ne',hm₀.ne',hm₁.ne',hW₀.ne']; ring
      _ ≤ _ := by
        unfold d
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsize hδ.le) (by norm_num)
  have hc : B⁻¹ ≤ c := hd.trans (calc
    d ≤ ((h:ℝ)*(1/N))/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδN hh₀.le) (by norm_num)
    _ = c := by unfold c; rw [mul_one_div,div_div,mul_comm N])
  have hcd : B⁻¹^(m+m*m) ≤ c^m*d^(m*m) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hB).le hc _)
      (pow_le_pow_left₀ (inv_pos.mpr hB).le hd _) (by positivity)
      (pow_nonneg ((inv_pos.mpr hB).le.trans hc) _)
  have hden : (c^m*d^(m*m))⁻¹ ≤ B^(m+m*m) := by
    simpa only [inv_pow,inv_inv] using inv_anti₀ (pow_pos (inv_pos.mpr hB) _) hcd
  exact hb.trans (mul_le_mul_of_nonneg_right hden (by positivity))

private theorem eventually_gaussianEndpoint_majorant_le {ε : ℝ} {R : ℕ}
    (hR : 0 < R) (hRε : 6 ≤ (R:ℝ)*ε*Real.log 2) :
    ∀ᶠ n : ℕ in atTop,
      let m := gaussianEndpointSamples R n
      gaussianEndpointDensityFactor R n ^ (m+m*m) * (2*gaussianEndpointSampleThreshold ε n)^m ≤
        (((n:ℝ)+1)^5)⁻¹ := by
  obtain ⟨C,hC,hboxes⟩ := exists_eventually_gaussianEndpointBoxes_le_loglog
  let A := (R:ℝ)*C
  let D := Real.log 64+Real.log 6+2+2*A
  let E := Real.log (48*Real.exp 1)+1
  let T := (A+A^2)*D+A*E
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hR) hC
  have h₆₄ : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have h₆ : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have h₄₈ : 0 ≤ Real.log (48*Real.exp 1) := Real.log_nonneg (by
    nlinarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1)])
  have hD : 0 ≤ D := by unfold D; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have ht : Tendsto (fun x : ℝ => Real.log x^3/x) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have htx : Tendsto
      (fun n : ℕ => T*(Real.log (Real.log ((n:ℝ)+1))^3/Real.log ((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (ht.comp tendsto_log_degree_succ_atTop).const_mul T
  have hrem := htx.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hrem,hboxes,eventually_gaussianEndpointSpan_bounds,
    tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_log_degree_succ_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with n ht' hM hW hx hℓ
  dsimp only
  let N := (n:ℝ)+1
  let x := Real.log N
  let ℓ := Real.log x
  let m := gaussianEndpointSamples R n
  let k := gaussianEndpointRootThreshold ε n
  let W := gaussianEndpointSpan n
  let B := gaussianEndpointDensityFactor R n
  let L := 48*Real.exp 1*x
  change 1 ≤ ℓ at hℓ
  change 1 ≤ x at hx
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  have hℓ₀ : 0≤ℓ := zero_le_one.trans hℓ
  have hm₀ : 0<(m:ℝ) := Nat.cast_pos.mpr (gaussianEndpointSamples_pos hR)
  have hW₀ : 0<W := zero_lt_one.trans_le (gaussianEndpointSpan_ge_one n)
  have hB₀ : 0<B := by change 0<64*W*(m:ℝ)*((m:ℝ)+1); positivity
  have hL₀ : 0<L := by unfold L; positivity
  have hm : (m:ℝ) ≤ A*ℓ := by
    change (R*(gaussianEndpointLastBox n+1):ℕ) ≤ A*ℓ
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,show A*ℓ=(R:ℝ)*(C*ℓ) by unfold A; ring]
    exact mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
  have hlogW : Real.log W ≤ Real.log 6+2*ℓ := by
    have h := Real.log_le_log hW₀ hW.2
    change Real.log W ≤ Real.log (6*x^2) at h
    simpa only [Real.log_mul (by norm_num : (6:ℝ)≠0) (pow_ne_zero _ hx₀.ne'),
      Real.log_pow,Nat.cast_ofNat] using h
  have hlogm : Real.log (m:ℝ) ≤ (m:ℝ) := (Real.log_le_sub_one_of_pos hm₀).trans (sub_le_self _ zero_le_one)
  have hlogm' : Real.log ((m:ℝ)+1) ≤ (m:ℝ) := by
    simpa only [add_sub_cancel_right] using Real.log_le_sub_one_of_pos (show 0<(m:ℝ)+1 by positivity)
  have hlogB : Real.log B ≤ D*ℓ := by
    change Real.log (64*W*(m:ℝ)*((m:ℝ)+1)) ≤ D*ℓ
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hm₀.ne',
      Real.log_mul (by norm_num) hW₀.ne']
    unfold D
    nlinarith only [hlogW,hlogm,hlogm',hm,
      mul_le_mul_of_nonneg_left hℓ (add_nonneg h₆₄ h₆)]
  have hlogL : Real.log L ≤ E*ℓ := by
    unfold L E
    rw [Real.log_mul (by positivity) hx₀.ne']
    change Real.log (48*Real.exp 1)+ℓ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hℓ h₄₈]
  have hpow : (m:ℝ)+(m:ℝ)*(m:ℝ) ≤ (A+A^2)*ℓ^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (show ℓ≤ℓ^2 by
      simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hℓ hℓ₀) hA.le
    have h₂ := pow_le_pow_left₀ hm₀.le hm 2
    nlinarith only [h₁,h₂,hm]
  have hsum : ((m:ℝ)+(m:ℝ)*(m:ℝ))*Real.log B+(m:ℝ)*Real.log L ≤ T*ℓ^3 := by
    have h₁ := mul_le_mul hpow hlogB (Real.log_nonneg (by
      change 1≤64*W*(m:ℝ)*((m:ℝ)+1)
      have h : (1:ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (gaussianEndpointSamples_pos hR))
      have h' := gaussianEndpointSpan_ge_one n
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h') h) (by linarith))) (by positivity)
    have h₂ := mul_le_mul hm hlogL (Real.log_nonneg (by
      unfold L
      exact one_le_mul_of_one_le_of_one_le (by nlinarith [Real.one_le_exp (show 0≤(1:ℝ) by norm_num)]) hx))
      (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (show ℓ^2≤ℓ^3 by
      rw [pow_succ]
      exact le_mul_of_one_le_right (sq_nonneg _) hℓ) (mul_nonneg hA.le hE)
    unfold T
    nlinarith only [h₁,h₂,h₃]
  have hT : T*ℓ^3≤x := by
    change T*(ℓ^3/x)≤1 at ht'
    rwa [←mul_div_assoc,div_le_one hx₀] at ht'
  have hK : ε*x ≤ (k:ℝ)*((gaussianEndpointLastBox n:ℝ)+1) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hmk : ((R:ℝ)*ε)*x ≤ (m:ℝ)*(k:ℝ) := by
    change ((R:ℝ)*ε)*x ≤ (↑(R*(gaussianEndpointLastBox n+1)) : ℝ)*(k:ℝ)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) R)]
  have hdecay : 6*x ≤ (m:ℝ)*(k:ℝ)*Real.log 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hRε hx₀.le,
      mul_le_mul_of_nonneg_right hmk (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  have he : B^(m+m*m)*(L*(1/2:ℝ)^k)^m =
      Real.exp (((m:ℝ)+(m:ℝ)*(m:ℝ))*Real.log B+(m:ℝ)*Real.log L-(m:ℝ)*(k:ℝ)*Real.log 2) := by
    nth_rw 1 [←Real.exp_log (show 0<B^(m+m*m)*(L*(1/2:ℝ)^k)^m by positivity)]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_mul (by positivity)
      (by positivity),Real.log_pow,one_div,Real.log_inv,Nat.cast_add,Nat.cast_mul]
    ring
  change B^(m+m*m)*(2*gaussianEndpointSampleThreshold ε n)^m≤(N^5)⁻¹
  rw [show 2*gaussianEndpointSampleThreshold ε n=L*(1/2:ℝ)^k by
    unfold gaussianEndpointSampleThreshold L k x N; ring,he]
  have hexp := Real.exp_le_exp.mpr
    (show ((m:ℝ)+(m:ℝ)*(m:ℝ))*Real.log B+(m:ℝ)*Real.log L-(m:ℝ)*(k:ℝ)*Real.log 2≤ -5*x by
      linarith only [hsum,hT,hdecay])
  refine hexp.trans_eq ?_
  rw [show -5*x= -(((5:ℕ):ℝ)*x) by norm_num,Real.exp_neg,Real.exp_nat_mul,
    Real.exp_log (by unfold N; positivity : 0<N)]

theorem summable_gaussianEndpointSamplesBad {ε : ℝ} {R : ℕ}
    (hR : 0 < R) (hRε : 6 ≤ (R:ℝ)*ε*Real.log 2) :
    Summable (fun n => gaussianCoefficientMeasure.real (gaussianEndpointSamplesBad ε R n)) := by
  have hsum : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
    have he (n : ℕ) : ((n:ℝ)+1)^(-2:ℝ) = (((n:ℝ)+1)^2)⁻¹ := by
      rw [show (-2:ℝ)= -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two]
    simpa only [Nat.cast_add,Nat.cast_one,he] using h
  apply hsum.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gaussianEndpointBlockSize_bounds hR,eventually_gaussianEndpoint_majorant_le hR hRε]
    with n hparams hprob
  obtain ⟨hh,hfit,hs,hsh,hsize,hboxes⟩ := hparams
  let M := gaussianEndpointLastBox n
  let W := gaussianEndpointSpan n
  let m := gaussianEndpointSamples R n
  let a := gaussianEndpointSampleThreshold ε n
  let N := (n:ℝ)+1
  have hN : 0<N := by unfold N; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ha : 0≤a := by
    unfold a gaussianEndpointSampleThreshold
    have hlog := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) : (1:ℝ)≤(n:ℝ)+1)
    positivity
  have hbox : (M:ℝ)+1≤N := by unfold N M; exact_mod_cast hboxes
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  unfold gaussianEndpointSamplesBad
  calc
    _ ≤ ∑ _ : Fin (M+1), (N^5)⁻¹ := (measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum (fun j _ => (gaussianEndpoint_singleBox_small_le
        (gaussianEndpointSamples_pos hR) hh hfit (gaussianEndpointSpan_ge_one n) rfl
        hs hsh hsize ha j).trans hprob))
    _ = ((M:ℝ)+1)*(N^5)⁻¹ := by simp [nsmul_eq_mul]
    _ ≤ N*(N^5)⁻¹ := mul_le_mul_of_nonneg_right hbox (by positivity)
    _ = (N^4)⁻¹ := by field_simp [hN.ne']
    _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))

end KacLimitSet2611
