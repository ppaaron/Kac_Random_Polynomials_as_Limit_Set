import KacLimitSet2611.GaussianJointSignChange

/-! Uniform small-interval asymptotics on compact families of distinct sites. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gaussianScaledSignProbability_mul_steps (u h : ι → ℝ) (hpos : ∀ i, 0 < h i) :
    (∏ i, h i) * gaussianScaledSignProbability u h =
      gaussianCoefficientMeasure.real (gaussianSimultaneousSignChange u h) := by
  have hd : 0 < ∏ i, h i := Finset.prod_pos (fun i _ => hpos i)
  rw [gaussianScaledSignProbability, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le),
    ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rfl

private theorem eventually_uniform_of_local {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {P : Set Y} {y₀ : Y} {U : Set (X × Y)}
    (hp : ∀ u ∈ K, U ∈ 𝓝[K ×ˢ P] (u,y₀)) :
    ∀ᶠ y in 𝓝[P] y₀, ∀ u ∈ K, (u,y) ∈ U := by
  let D := K ×ˢ P
  have hmem : U ∪ Dᶜ ∈ 𝓝ˢ (K ×ˢ {y₀}) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨u,h⟩ ⟨hu,hh⟩
    have hh' : h = y₀ := mem_singleton_iff.mp hh
    subst h
    filter_upwards [eventually_nhdsWithin_iff.mp (hp u hu)] with p hcond
    by_cases hD : p ∈ D
    · exact Or.inl (hcond hD)
    · exact Or.inr hD
  obtain ⟨V,hVU,hV,hKV⟩ := mem_nhdsSet.mp hmem
  have hU : U ∈ 𝓝ˢ[D] (K ×ˢ {y₀}) := by
    apply mem_nhdsSetWithin.mpr
    refine ⟨V,hV,hKV,?_⟩
    intro p hp
    exact (hVU hp.1).resolve_right (by simpa using hp.2)
  obtain ⟨W,hW,hKU⟩ := generalized_tube_lemma_right hK isCompact_singleton hU
  rw [nhdsSetWithin_singleton] at hW
  filter_upwards [hW] with h hh u hu
  exact hKU ⟨hu,hh⟩

set_option maxHeartbeats 1000000 in
theorem eventually_uniform_gaussianScaledSignProbability {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hinj : ∀ u ∈ K, Function.Injective u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[{h : ι → ℝ | ∀ i, 0 < h i}] 0,
      ∀ u ∈ K, |gaussianScaledSignProbability u h - gaussianSignChangeIntensity u| < ε := by
  let P := {h : ι → ℝ | ∀ i, 0 < h i}
  let D := K ×ˢ P
  let U := {p : (ι → ℝ) × (ι → ℝ) |
    |gaussianScaledSignProbability p.1 p.2 - gaussianSignChangeIntensity p.1| < ε}
  change ∀ᶠ h in 𝓝[P] 0, ∀ u ∈ K, (u,h) ∈ U
  apply eventually_uniform_of_local hK
  intro u hu
  let l := 𝓝[D] (u,(0 : ι → ℝ))
  have hfst : Tendsto (Prod.fst : (ι → ℝ) × (ι → ℝ) → ι → ℝ) l (𝓝 u) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (Prod.snd : (ι → ℝ) × (ι → ℝ) → ι → ℝ) l (𝓝 0) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD : ∀ᶠ p in l, p ∈ D := self_mem_nhdsWithin
  have hpos : ∀ᶠ p in l, ∀ i, 0 < p.2 i := hD.mono (fun _ hp => hp.2)
  have ht := tendsto_gaussianScaledSignProbability (ι := ι) (l := l) (hinj u hu) hfst hsnd hpos
  let ρ : (ι → ℝ) → ℝ := gaussianSignChangeIntensity
  have hρat : Tendsto ρ (𝓝 u) (𝓝 (ρ u)) :=
    continuousAt_gaussianSignChangeIntensity u (hinj u hu)
  have hρ : Tendsto (ρ ∘ Prod.fst) l (𝓝 (ρ u)) := hρat.comp hfst
  have he : Tendsto (fun p : (ι → ℝ) × (ι → ℝ) =>
      |gaussianScaledSignProbability p.1 p.2 - gaussianSignChangeIntensity p.1|) l (𝓝 0) := by
    simpa only [ρ,Function.comp_apply,sub_self,abs_zero] using (ht.sub hρ).abs
  exact (tendsto_order.mp he).2 ε hε

end KacLimitSet2611
