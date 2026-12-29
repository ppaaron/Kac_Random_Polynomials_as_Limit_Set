import KacLimitSet2611.ExponentialCoefficientLaw
import KacLimitSet2611.MeasurableKacRootCounts
import KacLimitSet2611.KacExteriorWindowAssembly
import KacLimitSet2611.GaussianBilateralLimsupLower
import KacLimitSet2611.RootLimsup

/-! The final transfer from the bilateral Gaussian limsup to the original
coefficient law. All hypotheses describe the specific window comparison
and zero counts needed in Proposition 4.2. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem isBoundedUnder_le_of_real_limsup_ne_zero {α : Type*} {F : Filter α}
    {f : α → ℝ} (h : limsup f F≠0) : IsBoundedUnder (· ≤ ·) F f := by
  by_contra! hb
  have he : {a : ℝ | ∀ᶠ x in map f F, x≤a}=∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr (fun a ha => hb ⟨a,ha⟩)
  rw [limsup,limsSup,he,Real.sInf_empty] at h
  exact h rfl

private theorem bounded_limsup_of_sub_tendsto_zero {f g : ℕ → ℝ} {c : ℝ}
    (hlo : ∀ n, 0≤g n) (hc : c≠0) (h : limsup g atTop=c)
    (ht : Tendsto (fun n => f n-g n) atTop (𝓝 0)) :
    IsBoundedUnder (· ≤ ·) atTop f ∧ limsup f atTop=c := by
  have hl : IsBoundedUnder (· ≥ ·) atTop g := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ g n
    exact Eventually.of_forall hlo
  have hu : IsBoundedUnder (· ≤ ·) atTop g := isBoundedUnder_le_of_real_limsup_ne_zero (h.trans_ne hc)
  constructor
  · obtain ⟨C,hC⟩ := hu
    change ∀ᶠ n : ℕ in atTop, g n≤C at hC
    refine ⟨C+1,?_⟩
    change ∀ᶠ n : ℕ in atTop, f n≤C+1
    filter_upwards [hC,ht.eventually (eventually_le_nhds zero_lt_one)] with n hn hn'
    linarith only [hn,hn']
  · have he : f=fun n => (f n-g n)+g n := funext (fun n => (sub_add_cancel _ _).symm)
    calc
      _ = limsup (fun n => (f n-g n)+g n) atTop := congrArg (fun u => limsup u atTop) he
      _ = _ := by rw [limsup_add_of_tendsto ht hl hu,zero_add,h]

theorem ae_kacExterior_limsup_eq_of_gaussian_comparison {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ)
    (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hprefix : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    (a : ℕ → ℝ)
    (ha : ∀ᶠ n : ℕ in atTop, 0<a n ∧ a n<gaussianFiniteCoreEndpoint n)
    (haratio : Tendsto (fun n => a n/Real.log (n:ℝ)) atTop (𝓝 0))
    (horigin : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (kacReciprocalOriginCount (ξ ω) n (a n):ℝ)/
      Real.log (n:ℝ)) atTop (𝓝 0))
    (hcomparison : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (kacReciprocalMainCount (ξ ω) n (a n) (gaussianFiniteCoreEndpoint n):ℝ)/
        Real.log (n:ℝ) -
        (gaussianDegreeExteriorZeroCount n (a n) (gaussianFiniteCoreEndpoint n) (g ω):ℝ)/
          Real.log (n:ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ,
      IsBoundedUnder (· ≤ ·) atTop (normalizedRootCount (ξ ω) {x | 1 < |x|}) ∧
      limsup (normalizedRootCount (ξ ω) {x | 1 < |x|}) atTop=kacCriticalLevel := by
  have hwindow : ∀ᶠ n : ℕ in atTop, 0≤a n ∧ a n<gaussianFiniteCoreEndpoint n :=
    ha.mono (fun _ hn => ⟨hn.1.le,hn.2⟩)
  have hG := hg.quasiMeasurePreserving.ae (gaussianDegreeExterior_ae_limsup_eq_critical a
    gaussianFiniteCoreEndpoint hwindow haratio tendsto_gaussianFiniteCoreEndpoint_div_log)
  have hE := ae_kacEndpointRootCount_div_log_tendsto_zero_of_logarithmic_coupling ξ g hg hprefix
  filter_upwards [hG,hE,horigin,hcomparison] with ω hgω he ho hm
  let F := normalizedRootCount (ξ ω) {x | 1 < |x|}
  let G (n : ℕ) := (gaussianDegreeExteriorZeroCount n (a n) (gaussianFiniteCoreEndpoint n) (g ω):ℝ)/
    Real.log (n:ℝ)
  let M (n : ℕ) := (kacReciprocalMainCount (ξ ω) n (a n) (gaussianFiniteCoreEndpoint n):ℝ)/Real.log (n:ℝ)
  have hd := tendsto_kacExterior_sub_main_of_origin_and_endpoints (ha.mono (fun _ hn => hn.1)) ho he.2
  change Tendsto (fun n => F n-M n) atTop (𝓝 0) at hd
  change Tendsto (fun n => M n-G n) atTop (𝓝 0) at hm
  have ht : Tendsto (fun n => F n-G n) atTop (𝓝 0) := by
    have h := hd.add hm
    rw [zero_add] at h
    refine h.congr (fun n => ?_)
    ring
  exact bounded_limsup_of_sub_tendsto_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
    ((div_pos zero_lt_one Real.pi_pos).trans kacCriticalLevel_gt).ne' hgω ht

theorem iidKac_limsup_eq_of_gaussian_comparison {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ)
    (hξ : MeasurePreserving ξ μ (iidCoefficientMeasure ν))
    (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hprefix : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    (a : ℕ → ℝ)
    (ha : ∀ᶠ n : ℕ in atTop, 0<a n ∧ a n<gaussianFiniteCoreEndpoint n)
    (haratio : Tendsto (fun n => a n/Real.log (n:ℝ)) atTop (𝓝 0))
    (horigin : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (kacReciprocalOriginCount (ξ ω) n (a n):ℝ)/
      Real.log (n:ℝ)) atTop (𝓝 0))
    (hcomparison : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (kacReciprocalMainCount (ξ ω) n (a n) (gaussianFiniteCoreEndpoint n):ℝ)/
        Real.log (n:ℝ) -
        (gaussianDegreeExteriorZeroCount n (a n) (gaussianFiniteCoreEndpoint n) (g ω):ℝ)/
          Real.log (n:ℝ)) atTop (𝓝 0))
    (hinner : ∀ᵐ ω ∂μ, Tendsto (normalizedRootCount (ξ ω) (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi))) :
    ∀ᵐ η ∂iidCoefficientMeasure ν,
      limsup (normalizedRootCount η {x | 1 < |x|}) atTop=kacCriticalLevel ∧
      limsup (normalizedRootCount η univ) atTop=1/Real.pi+kacCriticalLevel := by
  let p (η : ℕ → ℝ) :=
    limsup (normalizedRootCount η {x | 1 < |x|}) atTop=kacCriticalLevel ∧
    limsup (normalizedRootCount η univ) atTop=1/Real.pi+kacCriticalLevel
  have hp : MeasurableSet {η | p η} :=
    (measurableSet_eq_fun (Measurable.limsup measurable_normalizedRootCount_exterior) measurable_const).inter
      (measurableSet_eq_fun (Measurable.limsup measurable_normalizedRootCount_univ) measurable_const)
  have h : ∀ᵐ ω ∂μ, p (ξ ω) := by
    filter_upwards [ae_kacExterior_limsup_eq_of_gaussian_comparison ξ g hg hprefix a ha haratio
      horigin hcomparison,hinner] with ω hE hI
    exact ⟨hE.2,(total_limsup_eq_inner_add_exterior hI hE.1).trans (by rw [hE.2])⟩
  have he := (ae_map_iff hξ.measurable.aemeasurable hp).mpr h
  rwa [hξ.map_eq] at he

end KacLimitSet2611
