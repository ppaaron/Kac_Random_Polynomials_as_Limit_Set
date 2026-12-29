import KacLimitSet2611.KacForwardSymmetricStrip
import KacLimitSet2611.KacMainWindowLimsupTransfer

/-! The forward Gaussian comparison gives the entire inner strong law
under a logarithmic coupling and a logarithmic coefficient envelope. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

private theorem tendsto_const_div_log_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c/Real.log (n:ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
    (tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop).const_mul c

theorem ae_kac_inner_strong_law_of_logarithmic_coupling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    (hξ : ∀ᵐ ω ∂μ, ∃ j, ξ ω j≠0) {A : ℝ} (hA : 0 < A)
    (hcoeff : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, |ξ ω j| ≤ A*Real.log ((n:ℝ)+1)) :
    ∀ᵐ ω ∂μ, Tendsto (normalizedRootCount (ξ ω) (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi)) := by
  let G := gaussianForwardCoefficients ∘ g
  have hG : MeasurePreserving G μ gaussianCoefficientMeasure := gaussianForwardCoefficients_preserving.comp hg
  have hstrip := ae_kacForward_symmetric_integer_strip_count_comparison ξ G hG hc hξ
  have hlo := hG.quasiMeasurePreserving.ae (ae_gaussian_centered_core_shift_count_div_log_tendsto (-1))
  have hhi := hG.quasiMeasurePreserving.ae (ae_gaussian_centered_core_shift_count_div_log_tendsto 1)
  have hedges := (ae_kacEndpointRootCount_div_log_tendsto_zero_of_logarithmic_coupling ξ g hg hc).mono
    (fun _ h => h.1)
  filter_upwards [hstrip,hlo,hhi,hedges,hξ,hcoeff] with ω ⟨M,hM⟩ hLow hUp hEdge ⟨j,hj⟩ hC
  let J := max M 1
  have hJ₀ : 0 < J := zero_lt_one.trans_le (le_max_right _ _)
  let a := Real.tanh (J:ℝ)
  have ha : 0 < a := by simpa only [a,Real.tanh_zero] using real_tanh_strictMono (Nat.cast_pos.mpr hJ₀)
  let b := gaussianFiniteCoreEndpoint
  let W (n : ℕ) := Real.log (n:ℝ)
  let Q (n : ℕ) := kacPolynomial (ξ ω) n
  let α := G ω
  let c := (gaussianIntervalZeroCount (-(J:ℝ)) (J:ℝ) α:ℝ)+2
  have hcomp := tendsto_forward_compactCount_div_log_zero ⟨j,hj⟩ hA hC ha (Real.tanh_lt_one _)
  have hₗ := hLow.sub (tendsto_const_div_log_nat c)
  have hᵤ := ((hUp.add (tendsto_const_div_log_nat 2)).add hcomp).add hEdge
  rw [sub_zero] at hₗ
  simp only [add_zero] at hᵤ
  have hfloor : ∀ᶠ n : ℕ in atTop, (J:ℝ) ≤ b n :=
    (tendsto_gaussianFiniteCoreLength_atTop.eventually (eventually_ge_atTop (2*(J:ℝ)))).mono
      (fun n h => by change 2*(J:ℝ) ≤ 2*b n at h; linarith only [h])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hₗ hᵤ
  · filter_upwards [hM,hfloor] with n hcmp hnJ
    let K := ⌊b n⌋₊
    have hb₀ : 0 ≤ b n := (Nat.cast_nonneg J).trans hnJ
    have hK₁ : (K:ℝ) ≤ b n := Nat.floor_le hb₀
    have hK₂ : b n < (K:ℝ)+1 := Nat.lt_floor_add_one _
    have hJK : J ≤ K := Nat.le_floor hnJ
    have hd := (abs_le.mp (hcmp J (le_max_left _ _) hJ₀ K hJK
      (hK₁.trans (le_add_of_nonneg_right zero_le_one)))).1
    have hGlo := gaussianCenteredCount_le_strip_add_center (a:=(J:ℝ))
      (show b n+(-1) ≤ (K:ℝ) by linarith only [hK₂]) α
    have hsub : kacReciprocalMainWindow (J:ℝ) (K:ℝ) ⊆ Icc (-1:ℝ) 1 := by
      intro x hx
      rcases hx with h | h
      · exact ⟨(neg_le_neg (Real.tanh_lt_one _).le).trans h.1,
          h.2.trans (by linarith only [Real.neg_one_lt_tanh (J:ℝ)])⟩
      · exact ⟨(Real.neg_one_lt_tanh _).le.trans h.1,h.2.trans (Real.tanh_lt_one _).le⟩
    have hPlo := realRootCount_mono (Q n) hsub
    change (gaussianIntervalZeroCount (-(b n+(-1))) (b n+(-1)) α:ℝ)/W n-c/W n ≤
      (realRootCount (Q n) (Icc (-1:ℝ) 1):ℝ)/W n
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
    have hGcast := (Nat.cast_le (α:=ℝ)).mpr hGlo
    have hPcast := (Nat.cast_le (α:=ℝ)).mpr hPlo
    push_cast at hGcast
    dsimp [c]
    linarith only [hd,hGcast,hPcast]
  · filter_upwards [hM,hfloor,eventually_ge_atTop j] with n hcmp hnJ hnj
    let K := ⌊b n⌋₊
    have hb₀ : 0 ≤ b n := (Nat.cast_nonneg J).trans hnJ
    have hK₁ : (K:ℝ) ≤ b n := Nat.floor_le hb₀
    have hK₂ : b n < (K:ℝ)+1 := Nat.lt_floor_add_one _
    have hJK : J ≤ K+1 := (Nat.le_floor hnJ).trans (Nat.le_succ _)
    have hk : ((K+1:ℕ):ℝ) ≤ b n+1 := by push_cast; linarith only [hK₁]
    have hd := (abs_le.mp (hcmp J (le_max_left _ _) hJ₀ (K+1) hJK hk)).2
    have ht : Real.tanh (b n) ≤ Real.tanh ((K+1:ℕ):ℝ) := real_tanh_strictMono.monotone (by
      push_cast
      exact hK₂.le)
    have hP₀ := kacPolynomial_ne_zero ⟨j,hnj,hj⟩
    have hN₀ : kacPolynomial (alternatingKacCoefficients (ξ ω)) n≠0 :=
      kacPolynomial_signed_ne_zero hnj hj (by norm_num : (-1:ℝ)≠0)
    have hPc := realRootCount_inner_le_forward_strip_add_compact_endpoint hP₀ hN₀ (a:=a) ht
    have hGc := (gaussianSymmetricStripCount_le_centered (Nat.cast_nonneg J)
      (Nat.cast_le.mpr hJK) α).trans (gaussianIntervalZeroCount_mono (neg_le_neg hk) hk α)
    have hPcast := (Nat.cast_le (α:=ℝ)).mpr hPc
    have hGcast := (Nat.cast_le (α:=ℝ)).mpr hGc
    push_cast at hPcast hd hGcast
    change (realRootCount (Q n) (Icc (-1:ℝ) 1):ℝ)/W n ≤
      (gaussianIntervalZeroCount (-(b n+1)) (b n+1) α:ℝ)/W n+2/W n+
      (realRootCount (Q n) (Icc (-a) a):ℝ)/W n+(kacEndpointRootCount n (ξ ω):ℝ)/W n
    rw [←add_div,←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
    change (realRootCount (Q n) (Icc (-1:ℝ) 1):ℝ) ≤
      (gaussianIntervalZeroCount (-(b n+1)) (b n+1) α:ℝ)+2+
      (realRootCount (Q n) (Icc (-a) a):ℝ)+(kacEndpointRootCount n (ξ ω):ℝ)
    change _ ≤ (realRootCount (Q n) (kacReciprocalMainWindow (J:ℝ) ((K:ℝ)+1)):ℝ)+
      (realRootCount (Q n) (Icc (-a) a):ℝ)+(kacEndpointRootCount n (ξ ω):ℝ) at hPcast
    linarith only [hd,hPcast,hGcast]

theorem iidKac_limsup_eq_of_logarithmic_coupling_and_origin
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ)
    (hξ : MeasurePreserving ξ μ (iidCoefficientMeasure ν)) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hsecond : (∫ x : ℝ, x^2 ∂ν)=1) (hExp : HasAbsoluteExponentialMoment ν)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    {β : ℝ} (hβ₀ : (3:ℝ)/4 < β) (hβ₁ : β < 1)
    (horigin : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (kacReciprocalOriginCount (ξ ω) n (kacMainWindowStart β n):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0)) :
    ∀ᵐ η ∂iidCoefficientMeasure ν,
      limsup (normalizedRootCount η {x | 1 < |x|}) atTop=kacCriticalLevel ∧
      limsup (normalizedRootCount η univ) atTop=1/Real.pi+kacCriticalLevel := by
  have hsec : (∫ η, (η 0)^2 ∂iidCoefficientMeasure ν)=1 := by
    have hm : AEStronglyMeasurable (fun x : ℝ => x^2) ν := (continuous_pow 2).aestronglyMeasurable
    exact ((iidCoefficient_hasLaw ν 0).integral_comp hm).trans hsecond
  have hx := ae_exists_nonzero_of_iid (μ := iidCoefficientMeasure ν)
    (fun j => measurable_pi_apply j) (iidCoefficient_independent ν)
    (fun j => (iidCoefficient_hasLaw ν j).identDistrib (iidCoefficient_hasLaw ν 0))
    (measure_nonzero_ne_zero_of_integral_sq_eq_one hsec)
  obtain ⟨A,hA,hcoeff⟩ := ae_iidCoefficient_log_envelope hExp
  exact iidKac_limsup_eq_of_logarithmic_coupling_and_origin_inner ξ g hξ hg hsecond hc hβ₀ hβ₁ horigin
    (ae_kac_inner_strong_law_of_logarithmic_coupling ξ g hg hc
      (hξ.quasiMeasurePreserving.ae hx) hA (hξ.quasiMeasurePreserving.ae hcoeff))

end KacLimitSet2611
