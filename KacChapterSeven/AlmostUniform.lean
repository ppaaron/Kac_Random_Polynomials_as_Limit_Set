import KacChapterSeven.RowLower

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

/-- A sequence of pathwise estimates with measurable sufficient conditions. -/
def Typical {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : ℕ → Ω → Prop) :=
  ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ A n) ∧ (∀ n ω, ω ∈ A n → P n ω)

section Typical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : ℕ → Ω → Prop}

theorem Typical.of_meas (hm : ∀ n, MeasurableSet {ω | P n ω})
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, P n ω) : Typical μ P :=
  ⟨fun n => {ω | P n ω},hm,h,fun _ _ h => h⟩

theorem Typical.of_ae (h : ∀ᵐ ω ∂μ, ∀ n, P n ω) : Typical μ P := by
  obtain ⟨B,hB,hme,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hb : ∀ᵐ ω ∂μ, ω ∉ B := ae_iff.mpr (by simpa using hz)
  exact ⟨fun _ => Bᶜ,fun _ => hme.compl,hb.mono (fun _ hω => Eventually.of_forall
    (fun _ => hω)),fun n ω hω => not_not.mp (fun hh => hω (hB (show ¬∀ k, P k ω from
      fun hk => hh (hk n))))⟩

theorem Typical.combine (h : Typical μ P) (k : Typical μ Q) :
    Typical μ (fun n ω => P n ω ∧ Q n ω) := by
  obtain ⟨A,hA,hp,hp'⟩ := h
  obtain ⟨B,hB,hq,hq'⟩ := k
  exact ⟨fun n => A n ∩ B n,fun n => (hA n).inter (hB n),
    (hp.and hq).mono (fun _ h => h.1.and h.2),fun n ω h => ⟨hp' _ _ h.1,hq' _ _ h.2⟩⟩

theorem Typical.push (h : Typical μ P) (hk : ∀ᶠ n in atTop, ∀ ω, P n ω → Q n ω) :
    Typical μ Q := by
  obtain ⟨A,hA,hp,hp'⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  refine ⟨fun n => A n ∩ {_ω : Ω | N ≤ n},fun n => (hA n).inter (MeasurableSet.const _),?_,?_⟩
  · exact hp.mono (fun _ h => h.and (eventually_ge_atTop N))
  · exact fun n ω h => hN _ h.2 ω (hp' _ _ h.1)

theorem Typical.tail [IsProbabilityMeasure μ] (h : Typical μ P) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∃ F : Set Ω, MeasurableSet F ∧ μ.real F ≤ δ ∧
      ∀ ω ∉ F, ∀ n ≥ K, P n ω := by
  obtain ⟨A,hA,hp,hp'⟩ := h
  let E (K : ℕ) := ⋃ n ≥ K, (A n)ᶜ
  have hm (K : ℕ) : MeasurableSet (E K) := MeasurableSet.iUnion (fun n =>
    MeasurableSet.iUnion (fun _ => (hA n).compl))
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ K in atTop, ω ∉ E K := by
    filter_upwards [hp] with ω hw
    obtain ⟨N,hN⟩ := eventually_atTop.mp hw
    filter_upwards [eventually_ge_atTop N] with K hK
    intro h
    obtain ⟨n,hn,hh⟩ := mem_iUnion₂.mp h
    exact hh (hN n (hK.trans hn))
  filter_upwards [(KacSecondMomentLimitSet.measureReal_tendsto_zero_of_ae_eventually_notMem hm
    hae).eventually (ge_mem_nhds hd)] with K hK
  exact ⟨E K,hm K,hK,fun ω hw n hn => hp' n ω (not_not.mp (fun h =>
    hw (mem_iUnion₂.mpr ⟨n,hn,h⟩)))⟩

end Typical

end KacChapterSeven
