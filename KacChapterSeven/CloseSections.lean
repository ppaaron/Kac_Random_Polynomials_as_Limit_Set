import KacChapterSeven.InwardTransverse

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def interiorRadius (K : ℕ) := 1 - 20 * Real.log ((K:ℝ)+1) / K

theorem interior_le_one (K : ℕ) : interiorRadius K ≤ 1 := by
  have hh := Real.log_nonneg (show 1 ≤ (K:ℝ)+1 by simp)
  exact sub_le_self _ (by positivity)

theorem interior_power {K j : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : |x| ≤ interiorRadius K) (hj : K ≤ j) :
    |x^j| ≤ 1 / ((K:ℝ)+1)^20 := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  let u := - (20 * Real.log ((K:ℝ)+1) / K)
  have he : |x| ≤ Real.exp u := hx.trans ((by unfold interiorRadius u; linarith : interiorRadius K ≤ u+1).trans (Real.add_one_le_exp _))
  rw [abs_pow]
  apply le_trans (pow_le_pow_of_le_one (abs_nonneg x) (hx.trans (interior_le_one K)) hj)
  apply (pow_le_pow_left₀ (abs_nonneg x) he K).trans
  rw [← Real.exp_nat_mul,show (K:ℝ)*u = -((20:ℕ) * Real.log ((K:ℝ)+1)) by
    unfold u; push_cast; field_simp,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity),one_div]

theorem tail_sum_small {K n : ℕ} (hK : 1 ≤ K) (hn : K ≤ n) (hn' : n ≤ 2*K)
    (f : ℕ → ℝ) (h : ∀ j, K < j → j ≤ n → |f j| ≤
      ((K:ℝ)+1)^3 * (2*((K:ℝ)+1)) * (1/((K:ℝ)+1)^20)) :
    |(∑ j ∈ Finset.range (K+1), f j) - (∑ j ∈ Finset.range (n+1), f j)| < jetTolerance K := by
  have hs : Finset.range (K+1) ⊆ Finset.range (n+1) := Finset.range_mono (by omega)
  let A := Finset.range (n+1) \ Finset.range (K+1)
  let R := (K:ℝ)+1
  have hR : 1 < R := by
    unfold R
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hp : 0 < R := zero_lt_one.trans hR
  have hc : (A.card : ℝ) ≤ R := by
    unfold A R
    rw [Finset.card_sdiff_of_subset hs,Finset.card_range,Finset.card_range]
    exact_mod_cast (by omega : n+1-(K+1) ≤ K+1)
  rw [abs_sub_comm,← Finset.sum_sdiff_eq_sub hs]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt (Finset.sum_le_card_nsmul A (fun j => |f j|)
    (R^3 * (2*R) * (1/R^20)) (fun j hj => by
      simp only [A,Finset.mem_sdiff,Finset.mem_range] at hj
      exact h j (by omega) (by omega)))
  rw [nsmul_eq_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity))
  change R * _ < 1/R^12
  have hR' : 2 ≤ R := by
    unfold R
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  field_simp
  exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^3) (pow_le_pow_left₀ (by norm_num) hR' 3)

theorem close_sections {K n : ℕ} (hK : 1 ≤ K) (hn : K ≤ n) (hn' : n ≤ 2*K)
    {ξ : Path} (hξ : ∀ i ≤ 2*K, |ξ i| ≤ ((K:ℝ)+1)^3)
    {x : ℝ} (hx : |x| ≤ interiorRadius K) :
    |kacEval ξ K x - kacEval ξ n x| < jetTolerance K ∧
    |deriv (kacEval ξ K) x - deriv (kacEval ξ n) x| < jetTolerance K := by
  rw [(hasDerivAt_kacEval ξ K x).deriv,(hasDerivAt_kacEval ξ n x).deriv]
  constructor
  · apply tail_sum_small hK hn hn'
    intro j hj hj'
    rw [abs_mul]
    exact mul_le_mul ((hξ j (by omega)).trans (le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) K]))) (interior_power hK hx hj.le) (abs_nonneg _) (by positivity)
  · apply tail_sum_small hK hn hn'
    intro j hj hj'
    rw [abs_mul,abs_mul,Nat.abs_cast]
    have hj'' : (j:ℝ) ≤ 2*((K:ℝ)+1) := by exact_mod_cast (by omega : j ≤ 2*(K+1))
    exact mul_le_mul (mul_le_mul (hξ j (by omega)) hj'' (by positivity) (by positivity))
      (interior_power hK hx (by omega)) (abs_nonneg _) (by positivity)

end KacChapterSeven
