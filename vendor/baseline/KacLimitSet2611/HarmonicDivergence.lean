import KacLimitSet2611.ResetRectangle
import Mathlib.Analysis.PSeries

/-! Quantitative analytic inputs sufficient for divergence of survival probabilities. -/

open Filter
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem not_summable_scaled_harmonic {c : ℝ} (hc : 0 < c) :
    ¬ Summable (fun n : ℕ => c / ((n : ℝ)+1)) := by
  intro hs
  have hs' : Summable (fun n : ℕ => c * (1 / ((n : ℝ)+1))) := by
    simpa only [mul_one_div] using hs
  have hh := (summable_mul_left_iff hc.ne').mp hs'
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hh

/-- An eventual positive harmonic lower bound, with any finite initial segment, suffices. -/
theorem tsum_eq_top_of_eventual_harmonic_lower_bound {a : ℕ → ℝ≥0∞} {c : ℝ}
    (hc : 0 < c)
    (hbound : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c / ((n : ℝ)+1)) ≤ a n) :
    ∑' n, a n = ⊤ := by
  by_contra hfinite
  have hs := ENNReal.summable_toReal hfinite
  apply not_summable_scaled_harmonic hc
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hbound] with n hn
  have hnonneg : 0 ≤ c / ((n : ℝ)+1) := by positivity
  have h := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hfinite n) hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, ENNReal.toReal_ofReal hnonneg] using h

/-- A positive limit of (n+1) times the probability yields the required harmonic bound. -/
theorem tsum_eq_top_of_positive_scaled_limit {a : ℕ → ℝ≥0∞} {c : ℝ}
    (hc : 0 < c)
    (hlim : Tendsto (fun n : ℕ => ((n : ℝ)+1) * (a n).toReal) atTop (𝓝 c)) :
    ∑' n, a n = ⊤ := by
  apply tsum_eq_top_of_eventual_harmonic_lower_bound (show 0 < c/2 by linarith)
  have he := hlim.eventually (lt_mem_nhds (show c/2 < c by linarith))
  filter_upwards [he] with n hn
  have hd : 0 < (n : ℝ)+1 := by positivity
  have hb : c/2 / ((n : ℝ)+1) ≤ (a n).toReal := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  exact (ENNReal.ofReal_le_ofReal hb).trans (ENNReal.ofReal_toReal_le)

end KacLimitSet2611
