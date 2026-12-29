import KacLimitSet2611.KacEndpointRootBounds
import KacLimitSet2611.KacPrefixApproximation

/-! The summable Gaussian sample events also control endpoint zeros of a
polynomial with small coefficient-prefix discrepancies. -/
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem tendsto_gaussianEndpointLastBox_atTop :
    Tendsto gaussianEndpointLastBox atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  let B := (4/3:ℝ)^k
  filter_upwards [eventually_gaussianEndpointSpan_bounds,
    tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (max 1 B))] with n hn hx
  have hx₁ : 1≤Real.log ((n:ℝ)+1) := (le_max_left _ _).trans hx
  have hxB : B≤Real.log ((n:ℝ)+1) := (le_max_right _ _).trans hx
  have hs : B ≤ gaussianEndpointSpan n := by
    exact hxB.trans ((by nlinarith only [hx₁,sq_nonneg (Real.log ((n:ℝ)+1)-1)] :
      Real.log ((n:ℝ)+1)≤4*(Real.log ((n:ℝ)+1))^2).trans hn.1)
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<4/3)).le_iff_le.mp hs

theorem eventually_gaussianEndpointBoxCount_le_mul_log {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (gaussianEndpointLastBox n:ℝ)+1 ≤ ε*Real.log ((n:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := exists_eventually_gaussianEndpointBoxes_le_loglog
  have ht : Tendsto (fun x : ℝ => C*(Real.log x/x)) atTop (𝓝 0) := by
    have hb : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [mul_zero] using hb.const_mul C
  filter_upwards [h,(ht.comp tendsto_log_degree_succ_atTop).eventually (eventually_le_nhds hε),
    tendsto_log_degree_succ_atTop.eventually (eventually_gt_atTop (0:ℝ))] with n hn h' hp
  change C*(Real.log (Real.log ((n:ℝ)+1))/Real.log ((n:ℝ)+1))≤ε at h'
  rw [←mul_div_assoc,div_le_iff₀ hp] at h'
  exact hn.trans h'

theorem eventually_quarter_power_error_le_gaussianEndpointThreshold {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^(1/4:ℝ)/Real.sqrt ((n:ℝ)+1) ≤
      (1/2:ℝ)^gaussianEndpointRootThreshold ε n := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_gaussianEndpointLastBox_atTop
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop (8*ε*Real.log 2)),
    tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (8*Real.log 2))] with n hM hx
  let N := (n:ℝ)+1
  let x := Real.log N
  let b := (gaussianEndpointLastBox n:ℝ)+1
  let k := gaussianEndpointRootThreshold ε n
  have hN : 0 < N := by unfold N; positivity
  have hx₀ : 0 ≤ x := (by positivity : 0≤8*Real.log 2).trans hx
  have hb : 0 < b := by unfold b; positivity
  have hM' : 8*ε*Real.log 2≤b := le_trans hM (le_add_of_nonneg_right zero_le_one)
  have hcoeff : ε*Real.log 2/b ≤ 1/8 := (div_le_iff₀ hb).mpr (by linarith only [hM'])
  have hk : (k:ℝ)<ε*x/b+1 := Nat.ceil_lt_add_one (by positivity)
  have hbound : (k:ℝ)*Real.log 2≤x/4 := by
    have hl := mul_le_mul_of_nonneg_right hk.le hlog₂.le
    have hr := mul_le_mul_of_nonneg_right hcoeff hx₀
    change 8*Real.log 2≤x at hx
    rw [show (ε*x/b+1)*Real.log 2=(ε*Real.log 2/b)*x+Real.log 2 by ring] at hl
    linarith only [hl,hr,hx]
  change N^(1/4:ℝ)/Real.sqrt N≤(1/2:ℝ)^k
  rw [Real.sqrt_eq_rpow,←Real.rpow_sub hN,show (1/4:ℝ)-1/2= -(1/4) by norm_num,
    Real.rpow_def_of_pos hN,←Real.exp_log (show 0<(1/2:ℝ)^k by positivity),
    Real.log_pow,show Real.log (1/2:ℝ) = -Real.log 2 by rw [one_div,Real.log_inv],Real.exp_le_exp]
  change x*(-(1/4)) ≤ _
  linarith only [hbound]

noncomputable def kacPositiveEndpointRootCount (n : ℕ) (ξ : ℕ → ℝ) : ℕ :=
  realRootCount (kacPolynomial ξ n) (Icc (Real.tanh (gaussianFiniteCoreEndpoint n)) 1)

private theorem kacEval_scale_coefficients (ξ : ℕ → ℝ) (n : ℕ) (y T : ℝ) :
    kacEval (fun j => ξ j/T) n y=kacEval ξ n y/T := by
  unfold kacEval
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem kacPositiveEndpointRootCount_le_of_good {ε : ℝ} (hε : 0≤ε) {n R : ℕ} {ξ g : ℕ → ℝ}
    (hx : 1≤Real.log ((n:ℝ)+1))
    (hs : finiteKacEndpointScale n (gaussianEndpointLastBox n)<1)
    (hc : 1-finiteKacEndpointScale n (gaussianEndpointLastBox n) ≤
      Real.tanh (gaussianFiniteCoreEndpoint n))
    (hg : g ∉ gaussianEndpointSamplesBad ε R n)
    (hprefix : g ∉ gaussianFinitePrefixBad n)
    (herror : ∀ j≤n+1, |kacSignedPrefixDifference ξ g 1 j| ≤ ((n:ℝ)+1)^(1/4:ℝ))
    (hthreshold : ((n:ℝ)+1)^(1/4:ℝ)/Real.sqrt ((n:ℝ)+1) ≤
      (1/2:ℝ)^gaussianEndpointRootThreshold ε n)
    (hboxes : (gaussianEndpointLastBox n:ℝ)+1 ≤ ε*Real.log ((n:ℝ)+1)) :
    (kacPositiveEndpointRootCount n ξ:ℝ) ≤ 2*ε*Real.log ((n:ℝ)+1) := by
  let N := (n:ℝ)+1
  let x := Real.log N
  let T := Real.sqrt N
  let η (j : ℕ) := ξ j/T
  let M := gaussianEndpointLastBox n
  let m := gaussianEndpointSamples R n
  let k := gaussianEndpointRootThreshold ε n
  have hT : 0<T := by unfold T N; positivity
  have hpow₁ : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow₀ : 0 ≤ (1/2:ℝ)^k := by positivity
  have hlog : 0≤x := zero_le_one.trans hx
  have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  by_cases hP : kacPolynomial ξ n=0
  · simp only [kacPositiveEndpointRootCount,hP,realRootCount_zero,Nat.cast_zero]
    exact (by linarith only [hboxes] : 0≤2*ε*x)
  have hP' : kacPolynomial η n≠0 := by
    intro h
    apply hP
    rw [kacPolynomial_eq_zero_iff] at h ⊢
    intro j hj
    exact (div_eq_zero_iff.mp (h j hj)).resolve_right hT.ne'
  have he (y : ℝ) : kacEval η n y=kacEval ξ n y/T := kacEval_scale_coefficients ξ n y T
  have hcount_eq (S : Set ℝ) : realRootCount (kacPolynomial η n) S=
      realRootCount (kacPolynomial ξ n) S := by
    rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP',realRootCount_eq_ncard_kacEval_of_ne_zero hP]
    simp only [he,div_eq_zero_iff,hT.ne',or_false]
  have hη (j : ℕ) (hj : j≤n+1) : |∑ i ∈ Finset.range j, η i|≤7*x := by
    have hg' : |gaussianNormalizedPrefix n j g|≤6*x := by
      apply le_of_not_gt
      intro h
      exact hprefix (mem_iUnion.mpr ⟨⟨j,by omega⟩,h⟩)
    have he' : (∑ i ∈ Finset.range j, η i) =
        gaussianNormalizedPrefix n j g+kacSignedPrefixDifference ξ g 1 j/T := by
      rw [gaussianNormalizedPrefix_eq]
      change (∑ i ∈ Finset.range j, ξ i/T) =
        (∑ i ∈ Finset.range j, g i/T)+kacSignedPrefixDifference ξ g 1 j/T
      simp only [kacSignedPrefixDifference,one_pow,one_mul,Finset.sum_sub_distrib,←Finset.sum_div]
      ring
    have hd : |kacSignedPrefixDifference ξ g 1 j/T|≤x := by
      rw [abs_div,abs_of_pos hT]
      exact (div_le_div_of_nonneg_right (herror _ hj) hT.le).trans
        (hthreshold.trans (hpow₁.trans hx))
    rw [he']
    exact (abs_add_le _ _).trans (by linarith only [add_le_add hg' hd])
  have hroot (j : Fin (M+1)) : realRootCount (kacPolynomial ξ n) (finiteKacEndpointBox n j)≤k := by
    apply Nat.le_of_not_gt
    intro hj
    apply hg
    refine mem_iUnion.mpr ⟨j, fun i => ?_⟩
    let y := finiteKacEndpointSample n j m i
    have hy₁ : y ∈ finiteKacEndpointBox n j := finiteKacEndpointSample_mem n j m i
    have hjs : finiteKacEndpointScale n j < 1 := (finiteKacEndpointScale_mono n (Nat.le_of_lt_succ j.isLt)).trans_lt hs
    have hy : y ∈ Icc 0 1 := ⟨(sub_nonneg.mpr hjs.le).trans hy₁.1,
      (finiteKacEndpointBox_subset n M j (Nat.le_of_lt_succ j.isLt) hy₁).2⟩
    rw [←hcount_eq] at hj
    have hh := kacEval_small_of_endpointBox_rootCount hP' hjs (mul_nonneg (by norm_num) hlog)
      hη (Nat.succ_le_of_lt hj) hy₁
    have hd : |kacEval g n y/T-kacEval ξ n y/T| ≤ (1/2:ℝ)^k := by
      rw [←sub_div,abs_div,abs_of_pos hT,abs_sub_comm]
      exact (div_le_div_of_nonneg_right (abs_kacEval_sub_le_of_abs_prefix hy herror) hT.le).trans hthreshold
    have hp : 1≤10*Real.exp 1*x := by
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hexp]) hx
    change |kacEval g n y/T| ≤ (24*Real.exp 1*x)*(1/2:ℝ)^k
    have heval : kacEval g n y/T=(kacEval g n y/T-kacEval ξ n y/T)+kacEval η n y := by
      rw [he]
      ring
    rw [heval]
    apply (abs_add_le _ _).trans
    have he' : 4*Real.exp 1*(7*x)*(1/2:ℝ)^(k+1)=(14*Real.exp 1*x)*(1/2:ℝ)^k := by rw [pow_succ]; ring
    rw [he'] at hh
    exact (add_le_add hd hh).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hp hpow₀])
  have hk : (k:ℝ)≤ε*x/((M:ℝ)+1)+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0≤ε*x/((M:ℝ)+1))).le
  have hcap := realRootCount_endpoint_cover_le ξ n M hc
  calc
    _ ≤ ((∑ j : Fin (M+1), realRootCount (kacPolynomial ξ n) (finiteKacEndpointBox n j) : ℕ):ℝ) := by
      exact_mod_cast hcap
    _ = ∑ j : Fin (M+1), (realRootCount (kacPolynomial ξ n) (finiteKacEndpointBox n j):ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _ : Fin (M+1), (k:ℝ) := Finset.sum_le_sum (fun j _ => Nat.cast_le.mpr (hroot j))
    _ = ((M:ℝ)+1)*(k:ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ ((M:ℝ)+1)*(ε*x/((M:ℝ)+1)+1) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = ε*x+((M:ℝ)+1) := by field_simp
    _ ≤ _ := by linarith only [hboxes]

end KacLimitSet2611
