import KacLimitSet2611.KacLimitIntervalTheorem

/-! Limit-point intervals for the proportions of real roots in the
inner and exterior regions, as in Section 5.1. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

private theorem mapClusterPt_inner_ratio {f g : ℕ → ℝ} {c u : ℝ}
    (hc : 0<c) (hu : 0<u) (ht : Tendsto f atTop (𝓝 c))
    (hg : ∀ n, 0≤g n) (h : HasKacLimitInterval g c u) (a : ℝ) :
    MapClusterPt a atTop (fun n => f n/g n) ↔ a∈Icc (c/u) 1 := by
  have hG₀ : IsBoundedUnder (· ≥ ·) atTop g := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤g n
    exact Eventually.of_forall hg
  have hG : ∀ᶠ n : ℕ in atTop, c/2<g n :=
    eventually_lt_of_lt_liminf (show c/2<liminf g atTop by rw [h.1]; linarith) hG₀
  have hF : ∀ᶠ n : ℕ in atTop, c/2<f n := ht.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨B,hB⟩ := isBoundedUnder_le_of_real_limsup_ne_zero (h.2.1.trans_ne hu.ne')
  change ∀ᶠ n : ℕ in atTop, g n≤B at hB
  let D := max B 1
  have hD : 0<D := zero_lt_one.trans_le (le_max_right _ _)
  have hε : 0<c/(2*D) := by positivity
  have he : ∀ᶠ n : ℕ in atTop, c/(2*D)≤f n/g n := by
    filter_upwards [hF,hG,hB] with n hnF hnG hnB
    have hpos : 0<g n := (half_pos hc).trans hnG
    have hnD := hnB.trans (le_max_left B (1:ℝ))
    calc
      _ = (c/2)/D := by ring
      _ ≤ (c/2)/g n := div_le_div_of_nonneg_left (by positivity) hpos hnD
      _ ≤ _ := div_le_div_of_nonneg_right hnF.le hpos.le
  constructor
  · intro ha
    obtain ⟨φ,hφ,hR⟩ := ha.tendsto_subseq
    have ha₀ : 0<a := hε.trans_le (ge_of_tendsto hR (hφ.tendsto_atTop.eventually he))
    have hh := (ht.comp hφ.tendsto_atTop).div hR ha₀.ne'
    have hsub : Tendsto (g ∘ φ) atTop (𝓝 (c/a)) := by
      apply hh.congr'
      filter_upwards [hφ.tendsto_atTop.eventually hF,hφ.tendsto_atTop.eventually hG] with n hf₀ hg₀
      change f (φ n)/(f (φ n)/g (φ n))=g (φ n)
      field_simp [((half_pos hc).trans hf₀).ne',((half_pos hc).trans hg₀).ne']
    obtain ⟨hl,hh⟩ := (h.2.2.1 (c/a)).mp ⟨φ,hφ,hsub⟩
    refine ⟨(div_le_iff₀ hu).mpr ?_,?_⟩
    · simpa only [mul_comm] using (div_le_iff₀ ha₀).mp hh
    · have hb := (le_div_iff₀ ha₀).mp hl
      exact (mul_le_mul_iff_right₀ hc).mp (by nlinarith only [hb])
  · intro ha
    have ha₀ : 0<a := (div_pos hc hu).trans_le ha.1
    have hl : c≤c/a := (le_div_iff₀ ha₀).mpr (by nlinarith only [mul_le_mul_of_nonneg_left ha.2 hc.le])
    have hr : c/a≤u := (div_le_iff₀ ha₀).mpr (by
      simpa only [mul_comm] using (div_le_iff₀ hu).mp ha.1)
    obtain ⟨φ,hφ,hL⟩ := (h.2.2.1 (c/a)).mpr ⟨hl,hr⟩
    have hlim := (ht.comp hφ.tendsto_atTop).div hL (div_pos hc ha₀).ne'
    rw [show c/(c/a)=a by field_simp [hc.ne',ha₀.ne']] at hlim
    exact hlim.mapClusterPt.of_comp hφ.tendsto_atTop

private theorem mapClusterPt_one_sub_iff {f : ℕ → ℝ} {a : ℝ} :
    MapClusterPt a atTop (fun n => 1-f n) ↔ MapClusterPt (1-a) atTop f := by
  constructor
  · intro h
    obtain ⟨φ,hφ,hL⟩ := h.tendsto_subseq
    have hT := (tendsto_const_nhds (x:=(1:ℝ))).sub hL
    have h' : Tendsto (f ∘ φ) atTop (𝓝 (1-a)) := by
      simpa only [Function.comp_apply,sub_sub_cancel] using hT
    exact h'.mapClusterPt.of_comp hφ.tendsto_atTop
  · intro h
    obtain ⟨φ,hφ,hL⟩ := h.tendsto_subseq
    have hT := (tendsto_const_nhds (x:=(1:ℝ))).sub hL
    rw [sub_sub_cancel] at hT
    exact hT.mapClusterPt.of_comp hφ.tendsto_atTop

noncomputable def kacRootProportion (ξ : ℕ → ℝ) (A : Set ℝ) (n : ℕ) : ℝ :=
  (realRootCount (kacPolynomial ξ n) A : ℝ)/realRootCount (kacPolynomial ξ n) univ

theorem iidKac_root_proportion_limit_sets
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (kacRootProportion ξ (Icc (-1:ℝ) 1))} =
        Icc ((1/Real.pi)/(1/Real.pi+kacCriticalLevel)) 1 ∧
      {a | MapClusterPt a atTop (kacRootProportion ξ {x | 1 < |x|})} =
        Icc 0 (1-(1/Real.pi)/(1/Real.pi+kacCriticalLevel)) := by
  filter_upwards [iidKac_theorem_one_two hExp hme hsq,
    iidKac_ae_inner_strong_law_of_finite_absolute_exponential_moment hExp hme hsq] with ξ hL hI
  let I := Icc (-1:ℝ) 1
  let E := {x : ℝ | 1 < |x|}
  let c := (1:ℝ)/Real.pi
  let u := c+kacCriticalLevel
  have hc : 0<c := div_pos zero_lt_one Real.pi_pos
  have hu : 0<u := add_pos hc (hc.trans kacCriticalLevel_gt)
  have h0 : IsBoundedUnder (· ≥ ·) atTop (normalizedRootCount ξ univ) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤normalizedRootCount ξ univ n
    exact Eventually.of_forall (normalizedRootCount_nonneg ξ univ)
  have hTot : ∀ᶠ n : ℕ in atTop, 0<normalizedRootCount ξ univ n := by
    exact eventually_lt_of_lt_liminf (hL.1.1 ▸ hc) h0
  have hEq (A : Set ℝ) : kacRootProportion ξ A =ᶠ[atTop]
      (fun n => normalizedRootCount ξ A n/normalizedRootCount ξ univ n) := by
    filter_upwards [hTot,tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (0:ℝ))] with n hN hlog
    have hC : (realRootCount (kacPolynomial ξ n) univ:ℝ)≠0 := by
      intro hz
      simp only [normalizedRootCount,hz,zero_div,lt_self_iff_false] at hN
    simp only [kacRootProportion,normalizedRootCount]
    field_simp [hC,hlog.ne']
  have hInner (a : ℝ) : MapClusterPt a atTop (kacRootProportion ξ I) ↔ a∈Icc (c/u) 1 := by
    have h := mapClusterPt_inner_ratio hc hu hI (normalizedRootCount_nonneg ξ univ) hL.1 a
    unfold MapClusterPt at h ⊢
    rw [Filter.map_congr (hEq I)]
    exact h
  have hOuter : kacRootProportion ξ E =ᶠ[atTop] (fun n => 1-kacRootProportion ξ I n) := by
    filter_upwards [hTot,hEq E,hEq I] with n hn hE hI'
    rw [hE,hI']
    have hAdd := normalizedRootCount_inner_add_exterior ξ n
    change _ = normalizedRootCount ξ I n + normalizedRootCount ξ E n at hAdd
    field_simp [hn.ne']
    linarith only [hAdd]
  constructor
  · exact Set.ext hInner
  · ext a
    change MapClusterPt a atTop (kacRootProportion ξ E) ↔ a∈Icc 0 (1-c/u)
    have he : MapClusterPt a atTop (kacRootProportion ξ E) ↔
        MapClusterPt a atTop (fun n => 1-kacRootProportion ξ I n) := by
      unfold MapClusterPt
      rw [Filter.map_congr hOuter]
    rw [he,mapClusterPt_one_sub_iff,hInner]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith only [h₂],by linarith only [h₁]⟩

end KacLimitSet2611
