import KacLimitSet2611.KacCompactRootSupport
import KacLimitSet2611.KacReversedSupportTail
import KacLimitSet2611.GaussianForwardCoordinates
import KacLimitSet2611.NonzeroCoefficients

/-! Almost-sure negligible root counts on every fixed compact interval
in the punctured reverse unit window. -/
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace KacLimitSet2611

private theorem eventually_kacCompactRootBudget_le {A a b r R ε : ℝ}
    (hA : 0<A) (ha : 0<a) (hb : 0<b)
    (hr : 0<r) (hrR : r<R) (hR : R<1)
    (haε : (1+(-Real.log (1-R))/(-Real.log (r/R)))*a<ε) :
    ∀ᶠ n : ℕ in atTop, b ≤ A*Real.log ((n:ℝ)+1) ∧
      kacCompactRootBudget r R (A*Real.log ((n:ℝ)+1)) b ⌊a*Real.log ((n:ℝ)+1)⌋₊ ≤
        ε*Real.log ((n:ℝ)+1) := by
  let D := -Real.log (r/R)
  let L := -Real.log (1-R)
  let C := 1+L/D
  let h (x : ℝ) := (Real.log (A/b)+Real.log x+L)/x
  have hR₀ := hr.trans hrR
  have hD : 0<D := neg_pos.mpr (Real.log_neg (div_pos hr hR₀) ((div_lt_one hR₀).mpr hrR))
  have hL : 0≤L := (neg_pos.mpr (Real.log_neg (sub_pos.mpr hR) (by linarith only [hR₀]))).le
  have hC : 0≤C := add_nonneg zero_le_one (div_nonneg hL hD.le)
  have hlog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh : Tendsto h atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ => (Real.log (A/b)+L)/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h₂ := h₁.add hlog
    rw [zero_add] at h₂
    refine h₂.congr (fun x => ?_)
    unfold h
    rw [←add_div,add_right_comm]
  have he : 0 < (ε-C*a)*D := mul_pos (sub_pos.mpr haε) hD
  filter_upwards [tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (b/A)),
    tendsto_log_degree_succ_atTop.eventually (eventually_gt_atTop 0),
    (hh.comp tendsto_log_degree_succ_atTop).eventually (eventually_le_nhds he)] with n hn hn' hn''
  let x := Real.log ((n:ℝ)+1)
  let k := ⌊a*x⌋₊
  change b/A≤x at hn
  change 0<x at hn'
  change h x≤(ε-C*a)*D at hn''
  have hleft := (div_le_iff₀ hA).mp hn
  refine ⟨by rwa [mul_comm] at hleft,?_⟩
  change kacCompactRootBudget r R (A*x) b k ≤ ε*x
  have hk : (k:ℝ)≤a*x := Nat.floor_le (mul_nonneg ha.le hn'.le)
  have hhd := (div_le_iff₀ hn').mp hn''
  change Real.log (A/b)+Real.log x+L ≤ (ε-C*a)*D*x at hhd
  have heq : Real.log (A*x/b)=Real.log (A/b)+Real.log x := by
    rw [show A*x/b=(A/b)*x by ring, Real.log_mul (div_pos hA hb).ne' hn'.ne']
  unfold kacCompactRootBudget
  rw [heq]
  change (k:ℝ)+(Real.log (A/b)+Real.log x+((k:ℝ)+1)*L)/D ≤ ε*x
  calc
    _ = C*(k:ℝ)+(Real.log (A/b)+Real.log x+L)/D := by unfold C; ring
    _ ≤ C*(a*x)+((ε-C*a)*x) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hk hC)
      apply (div_le_iff₀ hD).mpr
      convert hhd using 1
      ring
    _ = _ := by ring

theorem ae_reversed_compact_positiveCount_le_log_succ
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν ({0}ᶜ : Set ℝ) ≠ 0)
    (hExp : HasAbsoluteExponentialMoment ν) {r ε : ℝ} (hr : 0<r) (hr₁ : r<1) (hε : 0<ε) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop, ∀ η : ℕ → ℝ,
      (∀ j ≤ n, |η j| = |ξ (n-j)|) →
      (realRootCount (kacPolynomial η n) (Ioc 0 r):ℝ) ≤ ε*Real.log ((n:ℝ)+1) := by
  let R := (1+r)/2
  have hrR : r<R := by unfold R; linarith
  have hR₁ : R<1 := by unfold R; linarith
  let C := 1+(-Real.log (1-R))/(-Real.log (r/R))
  have hD : 0 < -Real.log (r/R) := neg_pos.mpr
    (Real.log_neg (div_pos hr (hr.trans hrR)) ((div_lt_one (hr.trans hrR)).mpr hrR))
  have hL : 0 ≤ -Real.log (1-R) :=
    (neg_pos.mpr (Real.log_neg (sub_pos.mpr hR₁) (by linarith only [hr.trans hrR]))).le
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hL hD.le)
  let a := ε/(2*C)
  have ha : 0<a := div_pos hε (by positivity)
  have haε : C*a<ε := by
    have h : C*a=ε/2 := by unfold a; field_simp
    rw [h]
    linarith
  obtain ⟨A,hA,hE⟩ := ae_iidCoefficient_log_envelope hExp
  obtain ⟨b,hb,hF⟩ := exists_ae_avoid_first_small_nonzero_reverse ν hν ha
  filter_upwards [hE,hF] with ξ hξ hbad
  filter_upwards [hξ,hbad,eventually_kacCompactRootBudget_le hA ha hb hr hrR hR₁ haε]
    with n hξn hn ⟨hbH,hB⟩ η hη
  by_contra! hh
  have hH (j : ℕ) (hj : j≤n) : |η j|≤A*Real.log ((n:ℝ)+1) := by
    rw [hη j hj]
    exact hξn _ (Nat.sub_le _ _)
  have hroots := kacFirstSmallNonzeroEvent_of_compact_roots hr hrR hR₁ hb hbH hH (hB.trans_lt hh)
  have he (j : ℕ) (hj : j<n+1) : |η j| = |ξ (reverseInitialKacIndex n j)| := by
    have h := Nat.le_of_lt_succ hj
    simpa only [reverseInitialKacIndex,h,if_true] using hη j h
  exact hn ((kacFirstSmallNonzeroEvent_congr_abs he).mp hroots)

private theorem realRootCount_negativeCompact_eq_positive_alternating
    (ξ : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    realRootCount (kacPolynomial ξ n) (Ico (-r) 0) =
      realRootCount (kacPolynomial (alternatingKacCoefficients ξ) n) (Ioc 0 r) := by
  let η := alternatingKacCoefficients ξ
  have hn (j : ℕ) : ((-1:ℝ)^j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hzero : kacPolynomial ξ n=0 ↔ kacPolynomial η n=0 := by
    rw [kacPolynomial_eq_zero_iff,kacPolynomial_eq_zero_iff]
    constructor
    · exact fun h j hj => mul_eq_zero.mpr (Or.inr (h j hj))
    · exact fun h j hj => (mul_eq_zero.mp (h j hj)).resolve_left (hn j)
  by_cases h : kacPolynomial ξ n=0
  · rw [h,hzero.mp h,realRootCount_zero,realRootCount_zero]
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero h,
    realRootCount_eq_ncard_kacEval_of_ne_zero (fun hz => h (hzero.mpr hz))]
  have he : (fun x : ℝ => -x) '' {x | x ∈ Ioc 0 r ∧ kacEval η n x = 0} =
      {x | x ∈ Ico (-r) 0 ∧ kacEval ξ n x = 0} := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      exact ⟨⟨neg_le_neg hy.2,neg_neg_of_pos hy.1⟩,(kacEval_alternating ξ n y).symm.trans hz⟩
    · rintro ⟨hx,hz⟩
      refine ⟨-x,⟨⟨neg_pos.mpr hx.2,?_⟩,?_⟩,neg_neg _⟩
      · simpa only [neg_neg] using neg_le_neg hx.1
      · rw [kacEval_alternating,neg_neg,hz]
  rw [←he,ncard_image_of_injective _ neg_injective]

private theorem eventually_log_degree_succ_le_twice : ∀ᶠ n : ℕ in atTop,
    Real.log ((n:ℝ)+1)≤2*Real.log (n:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hle : (n:ℝ)+1≤(n:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg (α := ℝ) n),hN]
  simpa only [Real.log_pow,Nat.cast_ofNat] using
    Real.log_le_log (by positivity : 0<(n:ℝ)+1) hle

theorem ae_reversed_punctured_compactCount_div_log_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hExp : HasAbsoluteExponentialMoment ν)
    (hsecond : (∫ x : ℝ, x^2 ∂ν)=1) {r : ℝ} (hr : 0<r) (hr₁ : r<1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, Tendsto (fun n : ℕ =>
      (realRootCount (kacPolynomial (reverseKacCoefficients n ξ) n) (Icc (-r) r \ {0}):ℝ)/
        Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hν : ν ({0}ᶜ : Set ℝ) ≠ 0 :=
    measure_nonzero_ne_zero_of_integral_sq_eq_one (X := id) hsecond
  have h := ae_all_iff.mpr (fun q : ℕ => ae_reversed_compact_positiveCount_le_log_succ hν hExp hr hr₁
    (show 0<1/(4*((q:ℝ)+1)) by positivity))
  filter_upwards [h] with ξ hξ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt hε
  filter_upwards [hξ q,eventually_log_degree_succ_le_twice,
    tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0)] with n hn hratio hlog
  let η := reverseKacCoefficients n ξ
  let R := (realRootCount (kacPolynomial η n) (Icc (-r) r \ {0}):ℝ)
  let δ := 1/(4*((q:ℝ)+1))
  change dist (R/Real.log (n:ℝ)) 0 < ε
  have hpos := hn η (fun _ _ => rfl)
  have hneg := hn (alternatingKacCoefficients η) (fun j _ => by
    simp only [alternatingKacCoefficients,η,reverseKacCoefficients,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul])
  have hsub : Icc (-r) r \ {0} ⊆ Ico (-r) 0 ∪ Ioc 0 r := by
    rintro x ⟨hx,hx₀⟩
    have h₀ : x ≠ 0 := hx₀
    rcases lt_or_gt_of_ne h₀ with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩
  have hcnt := (realRootCount_mono (kacPolynomial η n) hsub).trans
    (realRootCount_union_le (kacPolynomial η n) _ _)
  rw [realRootCount_negativeCompact_eq_positive_alternating] at hcnt
  have hcnt' : R ≤ (realRootCount (kacPolynomial (alternatingKacCoefficients η) n) (Ioc 0 r):ℝ) +
      (realRootCount (kacPolynomial η n) (Ioc 0 r):ℝ) := by
    unfold R
    exact_mod_cast hcnt
  have hR : R≤(1/((q:ℝ)+1))*Real.log (n:ℝ) := by
    change _ ≤ δ*Real.log ((n:ℝ)+1) at hpos hneg
    have hδ : 0≤δ := by unfold δ; positivity
    calc
      _ ≤ 2*δ*Real.log ((n:ℝ)+1) := by linarith only [hcnt',hpos,hneg]
      _ ≤ (2*δ)*(2*Real.log (n:ℝ)) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by unfold δ; field_simp; ring
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlog.le)]
  exact ((div_le_iff₀ hlog).mpr hR).trans_lt hq

end KacLimitSet2611

