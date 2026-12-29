import KacLimitSet2611.KacFiniteExponentialMomentInnerLaw
import Mathlib.Data.Nat.Log

/-! Dyadic interpolation for the inner strong law, following the reduction
from the dyadic concentration and maximal estimates in Do's Section 2. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

private theorem tendsto_binary_log_atTop : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^k : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hn

private theorem tendsto_dyadic_log_ratio :
    Tendsto (fun n : ℕ => Real.log (((2^Nat.log 2 n : ℕ):ℝ)) / Real.log (n:ℝ))
      atTop (𝓝 1) := by
  have hk : Tendsto (fun n : ℕ => ((Nat.log 2 n:ℕ):ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp tendsto_binary_log_atTop)
  have hLower : Tendsto (fun n : ℕ => 1-(((Nat.log 2 n:ℕ):ℝ)+1)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hk)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    let k := Nat.log 2 n
    have hN : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hk₁ : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have hl : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hLog : Real.log (n:ℝ) ≤ ((k:ℝ)+1)*Real.log 2 := by
      have hg : (n:ℝ) ≤ ((2:ℝ)^(k+1)) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
      have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hg
      simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using h
    have hNum : Real.log (((2^k : ℕ):ℝ))=(k:ℝ)*Real.log 2 := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    change 1-((k:ℝ)+1)⁻¹ ≤ Real.log (((2^k:ℕ):ℝ))/Real.log (n:ℝ)
    rw [hNum,show 1-((k:ℝ)+1)⁻¹=(k:ℝ)/((k:ℝ)+1) by field_simp; ring]
    apply (div_le_div_iff₀ (by positivity : 0 < (k:ℝ)+1) hN).2
    nlinarith only [mul_le_mul_of_nonneg_left hLog hk₁]
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hN : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hpow := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    apply (div_le_iff₀ hN).2
    rw [one_mul]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)

/-- Summable oscillations on adjacent dyadic blocks extend an almost-sure
dyadic limit to all degrees. -/
theorem ae_tendsto_div_log_of_dyadic_summable_oscillations
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ℕ → Ω → ℝ) {c : ℝ}
    (hDyadic : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ =>
      A (2^k) ω / Real.log (((2^k : ℕ):ℝ))) atTop (𝓝 c))
    (hOsc : ∀ m : ℕ, Summable (fun k : ℕ => μ.real {ω | ∃ n : ℕ,
      2^k ≤ n ∧ n ≤ 2^(k+1) ∧
        Real.log (((2^k : ℕ):ℝ))/((m:ℝ)+1) < |A n ω - A (2^k) ω|})) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω / Real.log (n:ℝ)) atTop (𝓝 c) := by
  have hOscAE := ae_all_iff.mpr (fun m => ae_eventually_notMem_of_summable_measureReal (hOsc m))
  filter_upwards [hDyadic,hOscAE] with ω hω hOscω
  let k : ℕ → ℕ := Nat.log 2
  have hk : Tendsto k atTop atTop := tendsto_binary_log_atTop
  have hMain : Tendsto (fun n : ℕ => A (2^(k n)) ω / Real.log (n:ℝ)) atTop (𝓝 c) := by
    have h := (hω.comp hk).mul tendsto_dyadic_log_ratio
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hk.eventually (eventually_ge_atTop (1:ℕ)), eventually_ge_atTop (2:ℕ)] with n hn hn₂
    have hpow : 1 < (2:ℕ)^(k n) := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
    have hLog : 0 < Real.log (((2^(k n):ℕ):ℝ)) := Real.log_pos (by exact_mod_cast hpow)
    change (A (2^(k n)) ω / Real.log (((2^(k n):ℕ):ℝ))) *
      (Real.log (((2^(k n):ℕ):ℝ)) / Real.log (n:ℝ)) = _
    rw [div_mul_div_comm,mul_comm (Real.log (((2^(k n):ℕ):ℝ))) (Real.log (n:ℝ)),
      mul_div_mul_right _ _ hLog.ne']
  have hSmall : Tendsto (fun n : ℕ => (A n ω-A (2^(k n)) ω)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [hk.eventually (hOscω m),eventually_ge_atTop (2:ℕ)] with n hN hn
    have hpow := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hpow' := (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
    have hLog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hb : |A n ω-A (2^(k n)) ω| ≤ Real.log (((2^(k n):ℕ):ℝ))/((m:ℝ)+1) :=
      le_of_not_gt (fun he => hN ⟨n,hpow,hpow',he⟩)
    have hLog' : Real.log (((2^(k n):ℕ):ℝ)) ≤ Real.log (n:ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hLog]
    apply lt_of_le_of_lt _ hm
    apply (div_le_iff₀ hLog).2
    calc
      _ ≤ Real.log (n:ℝ)/((m:ℝ)+1) := hb.trans (div_le_div_of_nonneg_right hLog' (by positivity))
      _ = _ := by ring
  have hFinal := hMain.add hSmall
  rw [add_zero] at hFinal
  exact hFinal.congr (fun n => by rw [← add_div]; congr 1; ring)

/-- The weak-moment inner law follows from dyadic concentration and
summable within-block fluctuations of the actual distinct root counts. -/
theorem iidKac_inner_strong_law_of_dyadic_convergence_and_oscillations
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hDyadic : ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (fun k : ℕ => normalizedRootCount ξ (Icc (-1) 1) (2^k)) atTop (𝓝 (1/Real.pi)))
    (hOsc : ∀ m : ℕ, Summable (fun k : ℕ => (iidCoefficientMeasure ν).real {ξ | ∃ n : ℕ,
      2^k ≤ n ∧ n ≤ 2^(k+1) ∧ Real.log (((2^k : ℕ):ℝ))/((m:ℝ)+1) <
        |(realRootCount (kacPolynomial ξ n) (Icc (-1) 1):ℝ)-
          (realRootCount (kacPolynomial ξ (2^k)) (Icc (-1) 1):ℝ)|})) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      Tendsto (normalizedRootCount ξ (Icc (-1) 1)) atTop (𝓝 (1/Real.pi)) :=
  ae_tendsto_div_log_of_dyadic_summable_oscillations
    (fun n ξ => (realRootCount (kacPolynomial ξ n) (Icc (-1) 1):ℝ)) hDyadic hOsc

end KacLimitSet2611

