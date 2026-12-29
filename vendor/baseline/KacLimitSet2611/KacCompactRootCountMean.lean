import KacLimitSet2611.KacCompactCountMomentBounds
import KacLimitSet2611.KacBadCellProbabilityRate
import KacLimitSet2611.KacCoefficientNonconcentration

/-! The expected count in a fixed compact subinterval away from the
unit endpoints is negligible on the logarithmic scale. -/
open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

theorem iidKac_compact_expected_div_log_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hExp : HasAbsoluteExponentialMoment ν)
    {b : ℝ} (hb : 0<b) (hq : ν.real {x | |x|<b}<1)
    {r : ℝ} (hr : 0<r) (hr₁ : r<1) :
    Tendsto (fun n : ℕ => (∫ ξ, (realRootCount (kacPolynomial ξ n) (Icc (0:ℝ) r):ℝ)
      ∂iidCoefficientMeasure ν)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  classical
  obtain ⟨A,hA,C,hC,hTail⟩ := exists_coefficient_envelope_tail_of_exponential_moment hExp
  let μ := iidCoefficientMeasure ν
  let R := (1+r)/2
  have hrR : r<R := by unfold R; linarith
  have hR₁ : R<1 := by unfold R; linarith
  have hR : 0<R := hr.trans hrR
  let L := -Real.log (1-R)
  let D := -Real.log (r/R)
  have hL : 0≤L := (neg_pos.mpr (Real.log_neg (sub_pos.mpr hR₁) (by linarith))).le
  have hD : 0<D := neg_pos.mpr (Real.log_neg (div_pos hr hR) ((div_lt_one hR).mpr hrR))
  let W := 1+L/D
  have hW : 1≤W := le_add_of_nonneg_right (div_nonneg hL hD.le)
  let U (n : ℕ) := Real.log ((n:ℝ)+1)
  let H (n : ℕ) := max b (A*U n)
  let K (n : ℕ) := 1+(Real.log (H n/b)+L)/D
  let E (n : ℕ) := {ξ : ℕ → ℝ | ∃ j≤n, A*U n < |ξ j|}
  let f (n : ℕ) (ξ : ℕ → ℝ) := (realRootCount (kacPolynomial ξ n) (Icc (0:ℝ) r):ℝ)
  have hE (n : ℕ) : MeasurableSet (E n) := by
    have he : E n=⋃ j : Fin (n+1), {ξ : ℕ → ℝ | A*U n < |ξ j|} := by
      ext ξ
      simp only [E,mem_setOf_eq,mem_iUnion]
      exact ⟨fun ⟨j,hj,hv⟩ => ⟨⟨j,Nat.lt_succ_of_le hj⟩,hv⟩,
        fun ⟨j,hj⟩ => ⟨j.val,Nat.le_of_lt_succ j.isLt,hj⟩⟩
    rw [he]
    exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_pi_apply j.val).abs)
  have hDeg (n : ℕ) (ξ : ℕ → ℝ) : f n ξ≤n := by
    have h := realRootCount_mono (kacPolynomial ξ n) (subset_univ (Icc (0:ℝ) r))
    exact (Nat.cast_le.mpr h).trans (kacRealRootCount_le_degree ξ n)
  have hInt (n : ℕ) : Integrable (f n) μ := by
    have hm : Measurable (f n) :=
      (Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
        (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)
    refine Integrable.of_bound hm.aestronglyMeasurable (n:ℝ) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f n ξ from Nat.cast_nonneg _)]
    exact hDeg n ξ
  have hK (n : ℕ) : 0≤K n := by
    unfold K
    have hln := Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa only [one_mul] using le_max_left b (A*U n)))
    positivity
  have hDepth (n : ℕ) (ξ : ℕ → ℝ) : 0≤kacSmallPrefixDepth b n ξ := by
    unfold kacSmallPrefixDepth
    exact sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hPt (n : ℕ) (ξ : ℕ → ℝ) :
      f n ξ≤ W*kacSmallPrefixDepth b n ξ+K n+(E n).indicator (fun _ => (n:ℝ)) ξ := by
    by_cases hBad : ξ∈E n
    · rw [indicator_of_mem hBad]
      exact (hDeg n ξ).trans (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg ((zero_le_one : (0:ℝ)≤1).trans hW) (hDepth n ξ)) (hK n)))
    rw [indicator_of_notMem hBad,add_zero]
    have hEnv (j : ℕ) (hj : j≤n) : |ξ j|≤H n :=
      (le_of_not_gt fun h => hBad ⟨j,hj,h⟩).trans (le_max_right _ _)
    let S := (range (n+1)).filter (fun j : ℕ => b≤|ξ j|)
    by_cases hS : S.Nonempty
    · let j := S.min' hS
      have hJ := mem_filter.mp (min'_mem S hS)
      change j∈range (n+1) ∧ b≤|ξ j| at hJ
      have hj : j≤n := Nat.le_of_lt_succ (mem_range.mp hJ.1)
      have hsmall (k : ℕ) (hk : k<j) : |ξ k|<b :=
        lt_of_not_ge fun h => hk.not_ge (min'_le S k (mem_filter.mpr
          ⟨mem_range.mpr (hk.trans (mem_range.mp hJ.1)),h⟩))
      have hDj := kacSmallPrefixDepth_ge_of_all_small (n:=n) (by omega : j≤n+1) hsmall
      have hξ : ξ j≠0 := by
        intro hz
        rw [hz,abs_zero] at hJ
        exact hb.not_ge hJ.2
      have hB := realRootCount_compact_le_of_nonzero_coefficient hj hξ hEnv hr hrR hR₁
      let k := ((range j).filter (fun i => ξ i≠0)).card
      change (realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ) ≤
        (k:ℝ)+(Real.log (H n/|ξ j|)+((k:ℝ)+1)*L)/D at hB
      have hk : (k:ℝ)≤j := Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))
      have hlog : Real.log (H n/|ξ j|)≤Real.log (H n/b) :=
        Real.log_le_log (div_pos (hb.trans_le (le_max_left _ _)) (hb.trans_le hJ.2))
          (div_le_div_of_nonneg_left (hb.trans_le (le_max_left _ _)).le hb hJ.2)
      have hf : f n ξ≤(realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ)+1 := by
        have he : Icc (0:ℝ) r⊆Set.Ioc 0 r∪{0} := by
          intro x hx
          rcases lt_or_eq_of_le hx.1 with h | h
          · exact Or.inl ⟨h,hx.2⟩
          · exact Or.inr h.symm
        change (realRootCount (kacPolynomial ξ n) (Icc (0:ℝ) r):ℝ)≤_
        exact_mod_cast (((realRootCount_mono (kacPolynomial ξ n) he).trans
          (realRootCount_union_le (kacPolynomial ξ n) _ _)).trans
          (Nat.add_le_add_left (realRootCount_singleton_le_one (kacPolynomial ξ n) 0) _))
      have hB' : (realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ) ≤
          (k:ℝ)+(Real.log (H n/b)+((k:ℝ)+1)*L)/D :=
        hB.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hlog le_rfl) hD.le))
      calc
        _ ≤ (realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ)+1 := hf
        _ ≤ ((k:ℝ)+(Real.log (H n/b)+((k:ℝ)+1)*L)/D)+1 := add_le_add hB' le_rfl
        _ = W*(k:ℝ)+K n := by unfold W K; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hk.trans hDj) (zero_le_one.trans hW)) le_rfl
    · have hs (j : ℕ) (hj : j<n) : |ξ j|<b := lt_of_not_ge (fun hh => hS
        ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans (Nat.lt_succ_self _)),hh⟩⟩)
      have h := kacSmallPrefixDepth_ge_of_all_small (n:=n) (Nat.le_succ _) hs
      exact (hDeg n ξ).trans (h.trans ((le_mul_of_one_le_left (hDepth n ξ) hW).trans
        (le_add_of_nonneg_right (hK n))))
  let p := ν.real {x | |x|<b}
  let M := W/(1-p)+C
  have hMean (n : ℕ) : (∫ ξ, f n ξ ∂μ)≤M+K n := by
    have hDepthInt : Integrable (kacSmallPrefixDepth b n) μ := integrable_kacSmallPrefixDepth b n
    have hBadInt : Integrable ((E n).indicator (fun _ => (n:ℝ))) μ :=
      (integrable_const _).indicator (hE n)
    have hPrev : Integrable (fun ξ => W*kacSmallPrefixDepth b n ξ+K n) μ :=
      (hDepthInt.const_mul W).add (integrable_const (K n))
    have hP : (∫ ξ, f n ξ ∂μ)≤∫ ξ, W*kacSmallPrefixDepth b n ξ+K n+
        (E n).indicator (fun _ => (n:ℝ)) ξ ∂μ :=
      integral_mono (hInt n) (hPrev.add hBadInt) (hPt n)
    rw [integral_add hPrev hBadInt,integral_add (hDepthInt.const_mul W) (integrable_const (K n)),
      integral_const_mul,integral_const,probReal_univ,one_smul,
      integral_indicator_const _ (hE n),smul_eq_mul] at hP
    have hD1 := mul_le_mul_of_nonneg_left (integral_kacSmallPrefixDepth_le hq n) (zero_le_one.trans hW)
    have hB1 := mul_le_mul_of_nonneg_right (hTail n) (Nat.cast_nonneg n (α:=ℝ))
    have hN : 0<(n:ℝ)+1 := by positivity
    have hC1 : C*(((n:ℝ)+1)^3)⁻¹*(n:ℝ)≤C := by
      rw [←div_eq_mul_inv,mul_comm (C/(((n:ℝ)+1)^3)),←mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_comm C (((n:ℝ)+1)^3)]
      apply mul_le_mul_of_nonneg_right _ hC
      have hN₁ : 1≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact (le_add_of_nonneg_right zero_le_one).trans
        (by simpa only [pow_one] using (pow_le_pow_right₀ hN₁ (show 1≤3 by decide)))
    change μ.real (E n)*(n:ℝ)≤_ at hB1
    change W*(∫ ξ, kacSmallPrefixDepth b n ξ ∂μ)≤W*(1/(1-p)) at hD1
    unfold M
    change _≤ W/(1-p)+C+K n
    linarith only [hP,hD1,hB1,hC1,show W/(1-p)=W*(1/(1-p)) by ring]
  have hU : Tendsto U atTop atTop := by
    refine (tendsto_log_natCast_atTop.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    simp [U,Function.comp_apply,Nat.cast_add]
  have hR : Tendsto (fun n => Real.log (U n)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa only [pow_one,one_mul,add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h₂' := (h₂.comp hU).const_mul 2
    simp only [Function.comp_apply,mul_zero] at h₂'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂' ?_ ?_
    · filter_upwards [hU.eventually (eventually_ge_atTop (1:ℝ))] with n hn
      exact div_nonneg (Real.log_nonneg hn) (Real.log_natCast_nonneg n)
    · filter_upwards [hU.eventually (eventually_ge_atTop (1:ℝ)),
        eventually_ge_atTop (2:ℕ)] with n hn hn'
      have hL := log_degree_succ_le_two_log hn'
      have hPos : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
      rw [←mul_div_assoc, div_le_div_iff₀ hPos (zero_lt_one.trans_le hn)]
      change U n≤2*Real.log (n:ℝ) at hL
      nlinarith only [mul_le_mul_of_nonneg_left hL (Real.log_nonneg hn)]
  have hTerm : Tendsto (fun n => (M+K n)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    have hT := (tendsto_const_nhds (x:=M+1+(Real.log (A/b)+L)/D)).div_atTop tendsto_log_natCast_atTop
    have ht := hT.add (hR.div_const D)
    simp only [zero_div,add_zero] at ht
    apply ht.congr'
    filter_upwards [hU.eventually (eventually_ge_atTop (b/A)),
      hU.eventually (eventually_gt_atTop (0:ℝ))] with n hn hn'
    have he : H n=A*U n := max_eq_right (by
      simpa only [mul_comm (U n)] using (div_le_iff₀ hA).mp hn)
    unfold K
    rw [he,show A*U n/b=(A/b)*U n by ring,Real.log_mul (div_pos hA hb).ne' hn'.ne']
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTerm
    (Eventually.of_forall fun n => div_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _)) (Real.log_natCast_nonneg n))
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right (hMean n) (Real.log_natCast_nonneg n))

theorem iidKac_compact_expected_div_log_tendsto_zero_of_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hExp : HasAbsoluteExponentialMoment ν)
    (hme : (∫ x : ℝ,x ∂ν)=0) (hvar : (∫ x : ℝ,x^2 ∂ν)=1)
    {r : ℝ} (hr : 0<r) (hr₁ : r<1) :
    Tendsto (fun n : ℕ => (∫ ξ, (realRootCount (kacPolynomial ξ n) (Icc (0:ℝ) r):ℝ)
      ∂iidCoefficientMeasure ν)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨b,p,hb,hp,_,hP⟩ := exists_coefficient_interval_nonconcentration hExp hme hvar
  have hSub : {x : ℝ | |x|<b}⊆Icc (0-b) (0+b) := by
    intro x hx
    have hh := abs_lt.mp (show |x|<b from hx)
    simpa only [zero_sub,zero_add] using And.intro hh.1.le hh.2.le
  have hSmall := (measureReal_mono (μ:=ν) hSub).trans (hP 0)
  exact iidKac_compact_expected_div_log_tendsto_zero hExp hb
    (hSmall.trans_lt (by linarith)) hr hr₁

end KacLimitSet2611
