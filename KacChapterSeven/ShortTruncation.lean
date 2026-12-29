import KacChapterSeven.ShortAllowance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem finite_pair_compare :
    ∀ᶠ m in atTop, ∀ (n : ℕ), m ≤ n → ∀ (x g : Path),
      (∀ i ≤ n, |x i| ≤ (m:ℝ)+1) → (∀ i ≤ n, |g i| ≤ (m:ℝ)+1) →
      ∀ t : ℝ, |t| ≤ gaussianFiniteCoreEndpoint m → ∀ d e : ℝ, ((m:ℝ)+1)⁻¹ ≤ e →
        JetClose (kacSechEval x m) (kacSechEval g m) t d →
        JetClose (kacSechEval x n) (kacSechEval g n) t (e + d + e) := by
  filter_upwards [eventually_kacSechCore_value_deriv_truncation_le 1 0]
    with m h n hm x g hx hg t ht d e he hc
  simp only [add_zero,pow_one] at h
  have hu (u : Path) (hu : ∀ i ≤ n, |u i| ≤ (m:ℝ)+1) :
      JetClose (kacSechEval u n) (kacSechEval u m) t e := by
    have hv (i : ℕ) : |finitePath n u i| ≤ ((m:ℝ)+1)*((i:ℝ)+1) := by
      unfold finitePath
      split_ifs with hi
      · exact (hu _ hi).trans (le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      · rw [abs_zero]; positivity
    have h₁ : JetClose (kacSechPowerSeries (finitePath n u))
        (kacSechEval (finitePath n u) m) t ((m:ℝ)+1)⁻¹ := h _ hv _ ht
    rw [finitePath_series,finitePath_agree u hm] at h₁
    exact h₁.mono he
  exact ((hu x hx).trans hc).trans (hu g hg).symm

theorem RootPrefix.bound {n : ℕ} {g : Path} (hn : 1 ≤ n) (h : RootPrefix n g) :
    ∀ i ≤ n, |g i| ≤ 100*logHorizon n * Real.sqrt n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := horizon_pos n
  have hb (k : ℕ) (hk : k ≤ n+1) :
      |∑ i ∈ Finset.range k, g i| ≤ 12*logHorizon n*Real.sqrt n := by
    apply (h k hk).trans
    have hs : Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt n := by
      rw [Real.sqrt_le_iff]
      have hh : (k:ℝ) ≤ n+1 := by exact_mod_cast hk
      exact ⟨by positivity,by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith only [hn',hh]⟩
    linarith only [mul_le_mul_of_nonneg_left hs hp.le]
  intro i hi
  have huv := hb (i+1) (by omega)
  rw [Finset.sum_range_succ] at huv
  have hw := hb i (by omega)
  rw [abs_le] at hw huv ⊢
  constructor <;> linarith only [hw,huv]

end KacChapterSeven
