import KacLimitSet2611.KacOriginHeightFloorData
import KacLimitSet2611.KacOriginBandTotalSummability
import KacLimitSet2611.KacOriginBandTotalCountTail
import KacLimitSet2611.KacOriginGridBorelCantelli
import KacLimitSet2611.KacSignedReversalLaws
import KacLimitSet2611.KacCoefficientNonconcentration

/-! The summed band counts on either signed reversal are below any
prescribed logarithmic rate, almost surely along the entire degree sequence. -/
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology BigOperators

namespace KacLimitSet2611

set_option maxHeartbeats 1700000 in
theorem exists_ae_eventually_originBand_count_lt_log
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsecond : (∫ x : ℝ,x^2 ∂ν)=1)
    {β ε : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop, ∀ neg : Bool,
      let g : ℝ := 65/64
      let S := Finset.Ioc r₀ (originLastBand g (kacMainWindowStart β n))
      (originBandTotalCount (signedExtendedKacRow n neg ξ) n g S:ℝ) < ε*Real.log (n:ℝ) := by
  obtain ⟨r,p,hr,hp,hp₁,hgap⟩ := exists_coefficient_interval_nonconcentration hExp hmean hsecond
  obtain ⟨M,hM,a,ha,hMom⟩ := exists_coefficient_local_quadratic_mgf hExp hmean
  obtain ⟨A,_,hCap⟩ := ae_iidCoefficient_log_envelope hExp
  let μ := iidCoefficientMeasure ν
  let g : ℝ := 65/64
  let δ := ε/4
  let Λ := 4/δ
  have hg : 1 < g := by norm_num [g]
  have hg₁ : g ≤ 1+1/64 := by norm_num [g]
  have hδ : 0 < δ := by unfold δ; positivity
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hΛ₄ : 4≤Λ*δ := by unfold Λ; rw [div_mul_cancel₀ _ hδ.ne']
  obtain ⟨r₀,H,hH,K,hK,hTail⟩ :=
    exists_originBand_totalCount_good_tail (μ:=μ) (g:=g) (L:=Λ)
      (a:=1/32) (a₁:=1/16) (b:=1/8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hr hp hp₁.le hΛ hg hg₁
  obtain ⟨K',hK',H',hH',hFloor⟩ := exists_originDegreeHeightFloor_data hg hβ hβ₁ hδ (A:=A) hH hK
  let R (n : ℕ) := originLastBand g (kacMainWindowStart β n)
  let S (n : ℕ) := Finset.Ioc r₀ (R n)
  let T (n : ℕ) := originDegreeHeightTarget δ n
  let F (n : ℕ) := originDegreeHeightFloor K' H' n
  let Y (neg : Bool) (n j : ℕ) (ξ : ℕ → ℝ) := signedExtendedKacRow n neg ξ j
  let G (neg : Bool) (n : ℕ) := originBandGoodEvent (Y neg n) n g (S n) (F n) (T n)
  let X (neg : Bool) (n : ℕ) (ξ : ℕ → ℝ) := originBandTotalCount (fun i => Y neg n i ξ) n g (S n)
  let E (neg : Bool) (n : ℕ) := G neg n∩{ξ | T n+(S n).card*F n≤X neg n ξ}
  have hFit := eventually_origin_degree_support_fits hβ hβ₁ hg hδ
  have hSI : ∀ᶠ n : ℕ in atTop, S n⊆Finset.range (n+1) := by
    filter_upwards [hFit] with n hn
    intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Ioc.mp hr).2.trans hn.1))
  have hTI : ∀ᶠ n : ℕ in atTop, T n ≤ n := hFit.mono (fun n hn => hn.2.1)
  have hFI : ∀ᶠ n : ℕ in atTop, 0 < F n := hFloor.mono (fun n hn => hn.1.1)
  have hLF : ∀ᶠ n : ℕ in atTop, 8*Real.log (Real.log ((n:ℝ)+3))≤(F n:ℝ) :=
    hFloor.mono (fun n hn => hn.2.1)
  have h_grid (neg : Bool) : ∀ᵐ ξ ∂μ, ∀ᶠ n : ℕ in atTop, ∀ r∈S n,
      ∀ h∈Finset.Icc (F n) (T n),kacShortDerivativeGridGood (fun i => Y neg n i ξ) n h
        (originBandParameter g r) :=
    ae_eventually_origin_derivative_grids_good (Y neg) (fun n => iIndepFun_signedExtendedKacRow ν n neg)
      (fun n i => measurable_signedExtendedKacRow n neg i) hM.le ha hg.le
      (fun n i t ht => signedExtendedKacRow_local_mgf hMom n neg i t ht) S F T hSI hTI hFI hLF
  have h_good (neg : Bool) : ∀ᵐ ξ ∂μ, ∀ᶠ n : ℕ in atTop, ξ ∈ G neg n := by
    filter_upwards [hCap,h_grid neg] with ξ hC hG
    filter_upwards [hC,hG,hFloor] with n hC' hG' hF'
    refine ⟨?_,hG'⟩
    intro i hi
    have hv : |Y neg n i ξ|≤A*Real.log ((n:ℝ)+1) := by
      change |signedExtendedKacRow n neg ξ i|≤_
      rw [abs_signedExtendedKacRow_of_le n neg ξ hi]
      exact hC' (n-i) (Nat.sub_le _ _)
    exact ⟨hv.trans hF'.2.2.1.1,hv.trans hF'.2.2.1.2⟩
  have hform := summable_originBand_total_tail_bound hβ hβ₁ hg hδ hΛ₄ r₀
  have hbad (neg : Bool) : Summable (fun n => μ.real (E neg n)) := by
    apply hform.of_norm_bounded_eventually_nat
    filter_upwards [hFit,hFloor] with n hn hFn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    change μ.real (E neg n) ≤ ((T n:ℝ)+1)^(S n).card*Real.exp (-(Λ*(T n:ℝ)))
    apply hTail (iIndepFun_signedExtendedKacRow ν n neg)
      (measurable_signedExtendedKacRow n neg)
      (fun i z => signedExtendedKacRow_interval_nonconcentration hgap n neg i z)
      n (S n) (F n) (T n) hFn.1.2 hn.2.1
    · intro r hr
      have hmem := Finset.mem_Ioc.mp hr
      exact ⟨hmem.1.le,hFn.2.2.2 r hmem.2⟩
    · intro r hr h hh
      exact hn.2.2 r (Finset.mem_Ioc.mp hr).2 h hh
  have hcomp := eventually_originBand_count_threshold_le_log hβ hβ₁ hg hδ
    ((show (0:ℝ)≤8 by norm_num).trans hK') (zero_le_one.trans hH') r₀
  have hcount (neg : Bool) : ∀ᵐ ξ ∂μ, ∀ᶠ n : ℕ in atTop, (X neg n ξ:ℝ) < ε*Real.log (n:ℝ) := by
    filter_upwards [h_good neg,ae_eventually_notMem_of_summable_measureReal (hbad neg)] with ξ hg' hb
    filter_upwards [hg',hb,hcomp] with n hG hNo hCmp
    have hsmall : X neg n ξ < T n+(S n).card*F n := lt_of_not_ge (fun h => hNo ⟨hG,h⟩)
    have hCmp' : ((T n+(S n).card*F n:ℕ):ℝ)≤ε*Real.log (n:ℝ) := by
      convert hCmp using 1
      unfold δ
      ring
    exact (Nat.cast_lt.mpr hsmall).trans_le hCmp'
  refine ⟨r₀,?_⟩
  filter_upwards [hcount false,hcount true] with ξ hf ht
  filter_upwards [hf,ht] with n hf' ht'
  intro neg
  cases neg
  · exact hf'
  · exact ht'

end KacLimitSet2611

