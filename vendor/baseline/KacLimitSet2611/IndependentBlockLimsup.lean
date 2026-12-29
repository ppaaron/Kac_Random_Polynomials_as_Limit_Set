import KacLimitSet2611.ChernoffUpper
import Mathlib.Probability.BorelCantelli

/-! Independent replacement blocks and summable comparison failures.
Independence is imposed only on the replacement events, never on the original
degree-indexed root counts. Block probability estimates remain explicit inputs. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem ae_frequently_mem_of_independent_divergence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (E n)) (hi : iIndepSet E μ)
    (hdiv : ∑' n, μ (E n) = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ E n := by
  have hh : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
      (measure_limsup_eq_one hm hi hdiv)
  simpa only [mem_limsup_iff_frequently_mem] using hh

theorem ae_frequent_transfer_of_summable_failures
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E B A : ℕ → Set Ω}
    (hgood : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ω ∈ E j)
    (hbad : (∑' j, μ (B j)) ≠ ⊤)
    (htransfer : ∀ j, E j \ B j ⊆ A j) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ω ∈ A j := by
  filter_upwards [hgood, ae_eventually_notMem hbad] with ω he hb
  exact (he.and_eventually hb).mono (fun j hj => htransfer j hj)

/-- A high value somewhere in each successful late block yields infinitely
many high values of the original sequence; block endpoints need only tend to infinity. -/
theorem frequently_ge_of_frequent_block
    {x : ℕ → ℝ} {a : ℝ} {start : ℕ → ℕ} {A : ℕ → Prop}
    (hstart : Tendsto start atTop atTop) (hA : ∃ᶠ j in atTop, A j)
    (hblock : ∀ j, A j → ∃ n, start j ≤ n ∧ a ≤ x n) :
    ∃ᶠ n in atTop, a ≤ x n := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j, hj, hN⟩ := (hA.and_eventually (hstart.eventually (eventually_ge_atTop N))).exists
  obtain ⟨n, hn, hx⟩ := hblock j hj
  exact ⟨n, hN.trans hn, hx⟩

theorem ae_frequent_ge_of_independent_blocks
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E B : ℕ → Set Ω} {start : ℕ → ℕ} {x : ℕ → Ω → ℝ} {a : ℝ}
    (hm : ∀ j, MeasurableSet (E j)) (hi : iIndepSet E μ)
    (hdiv : ∑' j, μ (E j) = ⊤) (hbad : (∑' j, μ (B j)) ≠ ⊤)
    (hstart : Tendsto start atTop atTop)
    (hblock : ∀ j ω, ω ∈ E j → ω ∉ B j → ∃ n, start j ≤ n ∧ a ≤ x n ω) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, a ≤ x n ω := by
  have he := ae_frequently_mem_of_independent_divergence hm hi hdiv
  filter_upwards [he, ae_eventually_notMem hbad] with ω hω hb
  apply frequently_ge_of_frequent_block hstart (hω.and_eventually hb)
  intro j hj
  exact hblock j ω hj.1 hj.2

/-- Countably many subcritical block constructions determine the lower bound
on limsup. Eventual upper boundedness is required for the real limsup. -/
theorem ae_limsup_ge_of_countable_blocks
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : ℕ → Ω → ℝ} {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c))
    (hb : ∀ᵐ ω ∂μ, IsBoundedUnder (· ≤ ·) atTop (fun n => x n ω))
    (hfreq : ∀ k, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, a k ≤ x n ω) :
    ∀ᵐ ω ∂μ, c ≤ limsup (fun n => x n ω) atTop := by
  filter_upwards [hb, ae_all_iff.mpr hfreq] with ω hω hf
  exact le_of_tendsto ha (Eventually.of_forall
    (fun k => le_limsup_of_frequently_le (hf k) hω))

end KacLimitSet2611
